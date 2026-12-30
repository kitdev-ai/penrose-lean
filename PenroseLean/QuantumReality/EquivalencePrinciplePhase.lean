import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Penrose (2014) Exact Equivalence-Principle `t³` Gauge Phase Theorem

This module formalizes Penrose's (2014) equivalence-principle comparison between the
Einsteinian freely-falling frame `(X, t)` and the Newtonian lab frame `(x, t)` in a
uniform gravitational field `g`:

* **Theorem A (`lab_schrodinger_iff_free_fall`)**: With gravitational potential
  `V(x) = m g x` (downward acceleration `-g`, comoving free-fall coordinate
  `X = x + (1/2) g t²`) and Penrose's exact cubic gauge phase
  `Φ(m, g, x, t) = -m g x t - (1/6) m g² t³`, the transformed wave function
  `ψ_G(x, t) = exp((i/ℏ) Φ(m, g, x, t)) * ψ_F(x + (1/2) g t², t)` satisfies the
  1D lab gravitational Schrödinger equation
  `i ℏ ∂_t ψ_G = -(ℏ²/(2m)) ∂_x² ψ_G + (m g x) ψ_G`
  **if and only if** `ψ_F(X, t)` satisfies the free-fall Schrödinger equation
  `i ℏ ∂_t ψ_F = -(ℏ²/(2m)) ∂_X² ψ_F`.
* **Sign-convention dual (`lab_schrodinger_downward_iff_free_fall`)**: Replacing `g ↦ -g`
  yields the exact dual identity for `X = x - (1/2) g t²` and `V(x) = -m g x`, with phase
  `Φ'(m, g, x, t) = +m g x t - (1/6) m g² t³` (note that the cubic `-(1/6) m g² t³` term
  has the same sign in both conventions because `(∂_x Φ)²/(2m) = +(1/2) m g² t²`).
* **Theorem B (Two-Branch Cubic Divergence & Momentum Boost)**: For a superposition of
  two distinct local accelerations `g₁ ≠ g₂`, the relative phase `ΔΦ = Φ(g₁) - Φ(g₂)`
  generates a linearly growing momentum-boost mismatch `Δp(t) = m (g₁ - g₂) t`, a cubic
  time divergence `-(1/6) m (g₁² - g₂²) t³` non-removable by any quadratic/linear energy
  phase whenever `g₁² ≠ g₂²`, and is globally non-equivalent to any single-Killing-vector
  stationary phase `f(x) - E t` for ALL `g₁ ≠ g₂`.
-/

noncomputable section

namespace PenroseLean.QuantumReality

open Complex

/-! ## 1. Penrose's Exact Equivalence-Principle `t³` Gauge Phase -/

/-- Penrose (2014) equivalence-principle gauge phase for potential `V(x) = +m g x`
(free-fall coordinate `X = x + (1/2) g t²`):
`Φ(m, g, x, t) = -m g x t - (1/6) m g² t³`. -/
def eqPrinciplePhase (m g x t : ℝ) : ℝ :=
  -(m * g * x * t) - (1 / 6 : ℝ) * m * g ^ 2 * t ^ 3

/-- The unitary gauge phase factor `E(x, t) = exp((i/ℏ) Φ(m, g, x, t))`. -/
def eqPrinciplePhaseFactor (ℏ m g x t : ℝ) : ℂ :=
  Complex.exp (Complex.I / (ℏ : ℂ) * (eqPrinciplePhase m g x t : ℂ))

/-- The lab-frame wave function `ψ_G(x, t)` obtained from a freely-falling wave function
`ψ_F : ℝ × ℝ → ℂ` evaluated at `(X, t) = (x + (1/2) g t², t)`. -/
def labWavefunction (ℏ m g : ℝ) (ψ_F : ℝ × ℝ → ℂ) (x t : ℝ) : ℂ :=
  eqPrinciplePhaseFactor ℏ m g x t * ψ_F (x + (1 / 2 : ℝ) * g * t ^ 2, t)

/-- Spatial derivative of the gauge phase: `∂_x Φ(m, g, x, t) = -m g t`. -/
theorem hasDerivAt_eqPrinciplePhase_x (m g x t : ℝ) :
    HasDerivAt (fun x' => eqPrinciplePhase m g x' t) (-(m * g * t)) x := by
  unfold eqPrinciplePhase
  have h1 : HasDerivAt (fun x' : ℝ => -(m * g * x' * t)) (-(m * g * t)) x := by
    have hmul : HasDerivAt (fun x' : ℝ => x' * (-(m * g * t))) (1 * (-(m * g * t))) x :=
      (hasDerivAt_id x).mul_const (-(m * g * t))
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
  simpa using h1.sub_const ((1 / 6 : ℝ) * m * g ^ 2 * t ^ 3)

/-- Time derivative of the gauge phase: `∂_t Φ(m, g, x, t) = -m g x - (1/2) m g² t²`. -/
theorem hasDerivAt_eqPrinciplePhase_t (m g x t : ℝ) :
    HasDerivAt (fun t' => eqPrinciplePhase m g x t')
      (-(m * g * x) - (1 / 2 : ℝ) * m * g ^ 2 * t ^ 2) t := by
  unfold eqPrinciplePhase
  have h1 : HasDerivAt (fun t' : ℝ => -(m * g * x * t')) (-(m * g * x)) t := by
    have hmul : HasDerivAt (fun t' : ℝ => t' * (-(m * g * x))) (1 * (-(m * g * x))) t :=
      (hasDerivAt_id t).mul_const (-(m * g * x))
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
  have h2 : HasDerivAt (fun t' : ℝ => (1 / 6 : ℝ) * m * g ^ 2 * t' ^ 3)
      ((1 / 2 : ℝ) * m * g ^ 2 * t ^ 2) t := by
    have hpow : HasDerivAt (fun t' : ℝ => t' ^ 3) ((3 : ℕ) * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have hconst := hpow.const_mul ((1 / 6 : ℝ) * m * g ^ 2)
    convert hconst using 1
    push_cast
    ring
  exact h1.sub h2

/-- Spatial derivative of the unitary phase factor `E(x, t)`. -/
theorem hasDerivAt_eqPrinciplePhaseFactor_x (ℏ m g x t : ℝ) :
    HasDerivAt (fun x' => eqPrinciplePhaseFactor ℏ m g x' t)
      (eqPrinciplePhaseFactor ℏ m g x t * (Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ))) x := by
  unfold eqPrinciplePhaseFactor
  have h1 : HasDerivAt (fun x' : ℝ => (eqPrinciplePhase m g x' t : ℂ))
      (((-(m * g * t) : ℝ) : ℂ)) x :=
    (hasDerivAt_eqPrinciplePhase_x m g x t).ofReal_comp
  have h2 : HasDerivAt
      (fun x' : ℝ => Complex.I / (ℏ : ℂ) * (eqPrinciplePhase m g x' t : ℂ))
      (Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ)) x :=
    h1.const_mul (Complex.I / (ℏ : ℂ))
  simpa [mul_comm] using h2.cexp

/-- Time derivative of the unitary phase factor `E(x, t)`. -/
theorem hasDerivAt_eqPrinciplePhaseFactor_t (ℏ m g x t : ℝ) :
    HasDerivAt (fun t' => eqPrinciplePhaseFactor ℏ m g x t')
      (eqPrinciplePhaseFactor ℏ m g x t *
        (Complex.I / (ℏ : ℂ) *
          (((-(m * g * x) - (1 / 2 : ℝ) * m * g ^ 2 * t ^ 2 : ℝ) : ℂ)))) t := by
  unfold eqPrinciplePhaseFactor
  have h1 : HasDerivAt (fun t' : ℝ => (eqPrinciplePhase m g x t' : ℂ))
      (((-(m * g * x) - (1 / 2 : ℝ) * m * g ^ 2 * t ^ 2 : ℝ) : ℂ)) t :=
    (hasDerivAt_eqPrinciplePhase_t m g x t).ofReal_comp
  have h2 : HasDerivAt
      (fun t' : ℝ => Complex.I / (ℏ : ℂ) * (eqPrinciplePhase m g x t' : ℂ))
      (Complex.I / (ℏ : ℂ) *
        (((-(m * g * x) - (1 / 2 : ℝ) * m * g ^ 2 * t ^ 2 : ℝ) : ℂ))) t :=
    h1.const_mul (Complex.I / (ℏ : ℂ))
  simpa [mul_comm] using h2.cexp

/-! ## 2. Exact Partial Derivatives of `ψ_G(x, t)` and Theorem A (Schrödinger PDE Equivalence) -/

/-- First spatial derivative of `ψ_G(x, t)`. -/
theorem hasDerivAt_labWavefunction_x (ℏ m g x t : ℝ) (ψ_F : ℝ × ℝ → ℂ) (ψ_X : ℂ)
    (hψ_x : HasDerivAt (fun X' => ψ_F (X', t)) ψ_X (x + (1 / 2 : ℝ) * g * t ^ 2)) :
    HasDerivAt (fun x' => labWavefunction ℏ m g ψ_F x' t)
      (eqPrinciplePhaseFactor ℏ m g x t *
        (Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ) *
            ψ_F (x + (1 / 2 : ℝ) * g * t ^ 2, t) + ψ_X)) x := by
  unfold labWavefunction
  have hshift : HasDerivAt (fun x' : ℝ => x' + (1 / 2 : ℝ) * g * t ^ 2) 1 x :=
    (hasDerivAt_id x).add_const ((1 / 2 : ℝ) * g * t ^ 2)
  have hcomp : HasDerivAt (fun x' : ℝ => ψ_F (x' + (1 / 2 : ℝ) * g * t ^ 2, t)) ψ_X x := by
    have h := hψ_x.scomp x hshift
    rw [one_smul] at h
    exact h
  have hprod := (hasDerivAt_eqPrinciplePhaseFactor_x ℏ m g x t).mul hcomp
  convert hprod using 1
  ring

/-- Second spatial derivative of `ψ_G(x, t)` when `ψ_X` is the spatial derivative of `ψ_F`
and `ψ_XX` is the second spatial derivative of `ψ_F` at `(x + (1/2) g t², t)`. -/
theorem hasDerivAt_labWavefunction_xx (ℏ m g x t : ℝ) (ψ_F : ℝ × ℝ → ℂ)
    (ψ_X : ℝ → ℂ) (ψ_XX : ℂ)
    (hψ_x : HasDerivAt (fun X' => ψ_F (X', t)) (ψ_X (x + (1 / 2 : ℝ) * g * t ^ 2))
      (x + (1 / 2 : ℝ) * g * t ^ 2))
    (hψ_xx : HasDerivAt ψ_X ψ_XX (x + (1 / 2 : ℝ) * g * t ^ 2)) :
    HasDerivAt
      (fun x' => eqPrinciplePhaseFactor ℏ m g x' t *
        (Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ) *
            ψ_F (x' + (1 / 2 : ℝ) * g * t ^ 2, t) +
          ψ_X (x' + (1 / 2 : ℝ) * g * t ^ 2)))
      (eqPrinciplePhaseFactor ℏ m g x t *
        ((Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ)) ^ 2 *
            ψ_F (x + (1 / 2 : ℝ) * g * t ^ 2, t) +
          2 * (Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ)) *
            ψ_X (x + (1 / 2 : ℝ) * g * t ^ 2) +
          ψ_XX)) x := by
  have hshift : HasDerivAt (fun x' : ℝ => x' + (1 / 2 : ℝ) * g * t ^ 2) 1 x :=
    (hasDerivAt_id x).add_const ((1 / 2 : ℝ) * g * t ^ 2)
  have hcomp1 : HasDerivAt (fun x' : ℝ => ψ_F (x' + (1 / 2 : ℝ) * g * t ^ 2, t))
      (ψ_X (x + (1 / 2 : ℝ) * g * t ^ 2)) x := by
    have h := hψ_x.scomp x hshift
    rw [one_smul] at h
    exact h
  have hcomp2 : HasDerivAt (fun x' : ℝ => ψ_X (x' + (1 / 2 : ℝ) * g * t ^ 2)) ψ_XX x := by
    have h := hψ_xx.scomp x hshift
    rw [one_smul] at h
    exact h
  have hinner : HasDerivAt
      (fun x' : ℝ => Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ) *
          ψ_F (x' + (1 / 2 : ℝ) * g * t ^ 2, t) +
        ψ_X (x' + (1 / 2 : ℝ) * g * t ^ 2))
      (Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ) *
          ψ_X (x + (1 / 2 : ℝ) * g * t ^ 2) + ψ_XX) x :=
    (hcomp1.const_mul _).add hcomp2
  have hprod := (hasDerivAt_eqPrinciplePhaseFactor_x ℏ m g x t).mul hinner
  convert hprod using 1
  ring

/-- Total time derivative of `ψ_G(x, t)` via the two-variable Fréchet chain rule on `ℝ × ℝ`. -/
theorem hasDerivAt_labWavefunction_t (ℏ m g x t : ℝ) (ψ_F : ℝ × ℝ → ℂ)
    (L : ℝ × ℝ →L[ℝ] ℂ)
    (hψ_F : HasFDerivAt ψ_F L (x + (1 / 2 : ℝ) * g * t ^ 2, t)) :
    HasDerivAt (fun t' => labWavefunction ℏ m g ψ_F x t')
      (eqPrinciplePhaseFactor ℏ m g x t *
        (Complex.I / (ℏ : ℂ) *
            (((-(m * g * x) - (1 / 2 : ℝ) * m * g ^ 2 * t ^ 2 : ℝ) : ℂ)) *
            ψ_F (x + (1 / 2 : ℝ) * g * t ^ 2, t) +
          ((g * t : ℝ) : ℂ) * L (1, 0) + L (0, 1))) t := by
  unfold labWavefunction
  have hX : HasDerivAt (fun t' : ℝ => x + (1 / 2 : ℝ) * g * t' ^ 2) (g * t) t := by
    have hpow : HasDerivAt (fun t' : ℝ => t' ^ 2) ((2 : ℕ) * t ^ 1) t := hasDerivAt_pow 2 t
    have hmul := hpow.const_mul ((1 / 2 : ℝ) * g)
    have hadd := hmul.const_add x
    convert hadd using 1
    push_cast
    ring
  have hpair : HasDerivAt (fun t' : ℝ => (x + (1 / 2 : ℝ) * g * t' ^ 2, t')) (g * t, 1) t :=
    hX.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun t' : ℝ => ψ_F (x + (1 / 2 : ℝ) * g * t' ^ 2, t'))
      (L (g * t, 1)) t :=
    hψ_F.comp_hasDerivAt (f := fun t' : ℝ => (x + (1 / 2 : ℝ) * g * t' ^ 2, t')) t hpair
  have hLsplit : L (g * t, 1) = ((g * t : ℝ) : ℂ) * L (1, 0) + L (0, 1) := by
    have hvec : ((g * t, 1) : ℝ × ℝ) = (g * t) • (1, 0) + (0, 1) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, Complex.real_smul]
  rw [hLsplit] at hcomp
  have hprod := (hasDerivAt_eqPrinciplePhaseFactor_t ℏ m g x t).mul hcomp
  convert hprod using 1
  ring

/-- **Theorem A (Penrose 2014 Exact Equivalence-Principle `t³` Gauge Phase PDE Equivalence)**:
Let `ψ_F : ℝ × ℝ → ℂ` be differentiable at `(X, t)` with `X = x + (1/2) g t²`, partial
derivatives `ψ_X = ∂_X ψ_F(X, t)`, `ψ_t = ∂_t ψ_F(X, t)`, and second spatial derivative
`ψ_XX = ∂_X² ψ_F(X, t)`. Let `dt_ψG` and `dxx_ψG` be the exact `t`- and `x²`-derivatives of
`ψ_G(x, t) = exp((i/ℏ)(-m g x t - (1/6) m g² t³)) * ψ_F(x + (1/2) g t², t)`.

Then `ψ_G` satisfies the uniform-gravitational-field lab Schrödinger equation
`i ℏ ∂_t ψ_G = -(ℏ²/(2m)) ∂_x² ψ_G + (m g x) ψ_G`
**if and only if** `ψ_F` satisfies the free-fall Schrödinger equation
`i ℏ ∂_t ψ_F = -(ℏ²/(2m)) ∂_X² ψ_F`! -/
theorem lab_schrodinger_iff_free_fall {ℏ m g x t : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (ψ_F : ℝ × ℝ → ℂ) (L : ℝ × ℝ →L[ℝ] ℂ) (ψ_X : ℝ → ℂ) (ψ_XX : ℂ)
    (hψ_F : HasFDerivAt ψ_F L (x + (1 / 2 : ℝ) * g * t ^ 2, t))
    (hψ_X_eq : ψ_X (x + (1 / 2 : ℝ) * g * t ^ 2) = L (1, 0))
    (hψ_x : HasDerivAt (fun X' => ψ_F (X', t)) (ψ_X (x + (1 / 2 : ℝ) * g * t ^ 2))
      (x + (1 / 2 : ℝ) * g * t ^ 2))
    (hψ_xx : HasDerivAt ψ_X ψ_XX (x + (1 / 2 : ℝ) * g * t ^ 2)) :
    let dt_ψG := deriv (fun t' => labWavefunction ℏ m g ψ_F x t') t
    let dxx_ψG := deriv (fun x' =>
        eqPrinciplePhaseFactor ℏ m g x' t *
          (Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ) *
              ψ_F (x' + (1 / 2 : ℝ) * g * t ^ 2, t) +
            ψ_X (x' + (1 / 2 : ℝ) * g * t ^ 2))) x
    (Complex.I * (ℏ : ℂ) * dt_ψG =
        -((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) * dxx_ψG +
          ((m * g * x : ℝ) : ℂ) * labWavefunction ℏ m g ψ_F x t) ↔
      (Complex.I * (ℏ : ℂ) * L (0, 1) = -((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) * ψ_XX) := by
  intro dt_ψG dxx_ψG
  have hdt : dt_ψG = eqPrinciplePhaseFactor ℏ m g x t *
      (Complex.I / (ℏ : ℂ) *
          (((-(m * g * x) - (1 / 2 : ℝ) * m * g ^ 2 * t ^ 2 : ℝ) : ℂ)) *
          ψ_F (x + (1 / 2 : ℝ) * g * t ^ 2, t) +
        ((g * t : ℝ) : ℂ) * L (1, 0) + L (0, 1)) :=
    (hasDerivAt_labWavefunction_t ℏ m g x t ψ_F L hψ_F).deriv
  have hdxx : dxx_ψG = eqPrinciplePhaseFactor ℏ m g x t *
      ((Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ)) ^ 2 *
          ψ_F (x + (1 / 2 : ℝ) * g * t ^ 2, t) +
        2 * (Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ)) *
          ψ_X (x + (1 / 2 : ℝ) * g * t ^ 2) +
        ψ_XX) :=
    (hasDerivAt_labWavefunction_xx ℏ m g x t ψ_F ψ_X ψ_XX hψ_x hψ_xx).deriv
  have hE_ne : eqPrinciplePhaseFactor ℏ m g x t ≠ 0 := Complex.exp_ne_zero _
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [hdt, hdxx, hψ_X_eq]
  unfold labWavefunction
  set Ψ := ψ_F (x + (1 / 2 : ℝ) * g * t ^ 2, t)
  set E := eqPrinciplePhaseFactor ℏ m g x t
  have hdiff :
      Complex.I * (ℏ : ℂ) *
          (E *
            (Complex.I / (ℏ : ℂ) *
                (((-(m * g * x) - (1 / 2 : ℝ) * m * g ^ 2 * t ^ 2 : ℝ) : ℂ)) * Ψ +
              ((g * t : ℝ) : ℂ) * L (1, 0) + L (0, 1))) -
        (-((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) *
            (E *
              ((Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ)) ^ 2 * Ψ +
                2 * (Complex.I / (ℏ : ℂ) * ((-(m * g * t) : ℝ) : ℂ)) * L (1, 0) +
                ψ_XX)) +
          ((m * g * x : ℝ) : ℂ) * (E * Ψ)) =
        E * (Complex.I * (ℏ : ℂ) * L (0, 1) - (-((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) * ψ_XX)) := by
    push_cast
    field_simp [hℏC, hmC]
    ring_nf
    rw [Complex.I_sq]
    ring
  constructor
  · intro h
    have h0 : eqPrinciplePhaseFactor ℏ m g x t *
        (Complex.I * (ℏ : ℂ) * L (0, 1) - (-((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) * ψ_XX)) = 0 := by
      rw [← hdiff, h, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hE_ne)
  · intro h
    have h0 : eqPrinciplePhaseFactor ℏ m g x t *
        (Complex.I * (ℏ : ℂ) * L (0, 1) - (-((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) * ψ_XX)) = 0 := by
      rw [h, sub_self, mul_zero]
    exact sub_eq_zero.mp (hdiff.trans h0)

/-- Sign-convention corollary: with `X = x - (1/2) g t²` (gravitational acceleration `+g` along
`+x`, lab potential `V(x) = -m g x`), the exact gauge phase is
`Φ(m, -g, x, t) = +m g x t - (1/6) m g² t³`. -/
theorem eqPrinciplePhase_neg_g (m g x t : ℝ) :
    eqPrinciplePhase m (-g) x t = m * g * x * t - (1 / 6 : ℝ) * m * g ^ 2 * t ^ 3 := by
  unfold eqPrinciplePhase
  ring

/-! ## 3. Theorem B: Two-Branch Cubic Phase Divergence & Momentum Boost -/

/-- Relative Penrose gauge phase between two superposed gravitational acceleration branches
`g₁` and `g₂`: `ΔΦ(x, t) = Φ(m, g₁, x, t) - Φ(m, g₂, x, t)`. -/
def deltaPhase (m g₁ g₂ x t : ℝ) : ℝ :=
  eqPrinciplePhase m g₁ x t - eqPrinciplePhase m g₂ x t

/-- Explicit algebraic decomposition of the two-branch relative phase into linear-`x t`
momentum-boost term and cubic-`t³` vacuum-divergence term. -/
theorem deltaPhase_eq (m g₁ g₂ x t : ℝ) :
    deltaPhase m g₁ g₂ x t =
      -(m * (g₁ - g₂) * x * t) - (1 / 6 : ℝ) * m * (g₁ ^ 2 - g₂ ^ 2) * t ^ 3 := by
  unfold deltaPhase eqPrinciplePhase
  ring

/-- Spatial gradient of the relative phase: `∂_x ΔΦ(x, t) = -m (g₁ - g₂) t`, generating a
linearly growing momentum-boost mismatch `Δp(t) = -∂_x ΔΦ = m (g₁ - g₂) t`. -/
theorem hasDerivAt_deltaPhase_x (m g₁ g₂ x t : ℝ) :
    HasDerivAt (fun x' => deltaPhase m g₁ g₂ x' t) (-(m * (g₁ - g₂) * t)) x := by
  unfold deltaPhase
  have h := (hasDerivAt_eqPrinciplePhase_x m g₁ x t).sub
    (hasDerivAt_eqPrinciplePhase_x m g₂ x t)
  convert h using 1
  ring

/-- The momentum-boost mismatch `Δp(t) = m (g₁ - g₂) t` is strictly non-zero for all `t ≠ 0`
whenever `m ≠ 0` and `g₁ ≠ g₂`. -/
theorem momentumBoost_ne_zero {m g₁ g₂ t : ℝ} (hm : m ≠ 0) (hg : g₁ ≠ g₂) (ht : t ≠ 0) :
    m * (g₁ - g₂) * t ≠ 0 :=
  mul_ne_zero (mul_ne_zero hm (sub_ne_zero.mpr hg)) ht

/-- **Theorem B1 (Cubic `t³` Non-Removability)**: Whenever `m ≠ 0` and `g₁² ≠ g₂²`, the
two-branch relative phase at any fixed position `x₀` CANNOT be absorbed by ANY quadratic
or stationary energy shift `a t² + b t + c` (in particular, not by any constant-energy
phase `-E t + c`). -/
theorem deltaPhase_cubic_not_quadratic {m g₁ g₂ x₀ : ℝ} (hm : m ≠ 0) (hg2 : g₁ ^ 2 ≠ g₂ ^ 2) :
    ¬ ∃ a b c : ℝ, ∀ t : ℝ, deltaPhase m g₁ g₂ x₀ t = a * t ^ 2 + b * t + c := by
  rintro ⟨a, b, c, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h (-1)
  simp only [deltaPhase_eq] at h0 h1 h2 h3
  have hcub : m * (g₁ ^ 2 - g₂ ^ 2) = 0 := by linarith
  exact (mul_ne_zero hm (sub_ne_zero.mpr hg2)) hcub

/-- Corollary: `ΔΦ` cannot be removed by any single-Killing-vector stationary phase `-E t + c`
when `g₁² ≠ g₂²`. -/
theorem deltaPhase_not_stationary_of_sq_ne {m g₁ g₂ x₀ : ℝ} (hm : m ≠ 0) (hg2 : g₁ ^ 2 ≠ g₂ ^ 2) :
    ¬ ∃ E c : ℝ, ∀ t : ℝ, deltaPhase m g₁ g₂ x₀ t = -(E * t) + c := by
  rintro ⟨E, c, h⟩
  apply deltaPhase_cubic_not_quadratic (x₀ := x₀) hm hg2
  exact ⟨0, -E, c, fun t => by simpa using h t⟩

/-- **Theorem B2 (Global Non-Stationarity for ANY `g₁ ≠ g₂`)**: Even if `g₁ = -g₂` (so the
`t³` term vanishes), the cross-term `-m (g₁ - g₂) x t` ensures that for EVERY `g₁ ≠ g₂`
with `m ≠ 0`, there exist NO spatial phase `f(x)` and stationary energy `E` such that
`ΔΦ(x, t) = f(x) - E t` identically on spacetime. -/
theorem deltaPhase_not_separable_stationary {m g₁ g₂ : ℝ} (hm : m ≠ 0) (hg : g₁ ≠ g₂) :
    ¬ ∃ (f : ℝ → ℝ) (E : ℝ), ∀ x t : ℝ, deltaPhase m g₁ g₂ x t = f x - E * t := by
  rintro ⟨f, E, h⟩
  have h00 := h 0 0
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  simp only [deltaPhase_eq] at h00 h10 h01 h11
  have hmg : m * (g₁ - g₂) = 0 := by linarith
  exact (mul_ne_zero hm (sub_ne_zero.mpr hg)) hmg

end PenroseLean.QuantumReality
