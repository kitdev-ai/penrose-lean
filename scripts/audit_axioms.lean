import Lean
import PenroseLean

/-!
# Kernel-Level Axiom Audit for `PenroseLean`

Imports `PenroseLean`, runs `Lean.collectAxioms` across every theorem constant in the
`PenroseLean.*` namespace, and asserts that:
1. Every theorem depends exclusively on Lean's three standard foundational axioms:
   `[propext, Classical.choice, Quot.sound]`.
2. Zero constants declare custom axioms, depend on `sorryAx`, or use `native_decide`
   (`Lean.ofReduceBool` / `Lean.trustCompiler`).

Run from the repository root via:
```bash
lake env lean scripts/audit_axioms.lean
```
-/

open Lean Elab Command

private def allowedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

private def isPenroseLeanConst (n : Name) : Bool :=
  match n.components with
  | `PenroseLean :: _ => true
  | _ => false

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut theoremCount : Nat := 0
  let mut customAxiomCount : Nat := 0
  let mut sorryCount : Nat := 0
  let mut nativeDecideCount : Nat := 0
  let mut unexpected : Array (Name × Array Name) := #[]
  let mut usedAxioms : NameSet := {}

  for (name, cinfo) in env.constants.map₁.toList do
    if isPenroseLeanConst name then
      match cinfo with
      | .axiomInfo _ =>
        customAxiomCount := customAxiomCount + 1
        IO.eprintln s!"ERROR: Custom axiom declared in PenroseLean.*: {name}"
      | .thmInfo _ =>
        theoremCount := theoremCount + 1
        let axioms ← liftCoreM <| Lean.collectAxioms name
        for ax in axioms do
          usedAxioms := usedAxioms.insert ax
        if axioms.contains `sorryAx then
          sorryCount := sorryCount + 1
        if axioms.contains `Lean.ofReduceBool || axioms.contains `Lean.trustCompiler then
          nativeDecideCount := nativeDecideCount + 1
        let bad := axioms.filter fun ax => !allowedAxioms.contains ax
        if !bad.isEmpty then
          unexpected := unexpected.push (name, bad)
      | _ => pure ()

  let sortedUsed := usedAxioms.toList.mergeSort (·.toString < ·.toString)
  IO.println "PenroseLean Kernel Axiom Audit"
  IO.println s!"  Theorem constants audited : {theoremCount}"
  IO.println s!"  Custom axioms declared    : {customAxiomCount}"
  IO.println s!"  sorryAx dependencies      : {sorryCount}"
  IO.println s!"  native_decide deps        : {nativeDecideCount}"
  IO.println s!"  Axiom footprint           : {sortedUsed}"

  if customAxiomCount > 0 || sorryCount > 0 || nativeDecideCount > 0 || !unexpected.isEmpty then
    for (name, bad) in unexpected do
      IO.eprintln s!"ERROR: {name} uses disallowed axioms: {bad.toList}"
    throwError "PenroseLean axiom audit FAILED."

  if theoremCount == 0 then
    throwError "PenroseLean axiom audit FAILED: zero theorem constants found in PenroseLean.*."

  IO.println "AUDIT PASSED: All PenroseLean.* theorem constants depend strictly on [propext, Classical.choice, Quot.sound]."
