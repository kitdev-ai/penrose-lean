#!/usr/bin/env python3
"""Generate publication-grade vector figures for the PenroseLean companion paper."""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch

OUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "figures")
os.makedirs(OUT_DIR, exist_ok=True)

# Global publication styling
plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Liberation Serif", "Times New Roman"],
    "mathtext.fontset": "stix",
    "axes.edgecolor": "#334155",
    "axes.linewidth": 0.9,
    "xtick.color": "#334155",
    "ytick.color": "#334155",
    "text.color": "#0F172A",
    "figure.facecolor": "white",
    "savefig.facecolor": "white",
    "pdf.fonttype": 42,
    "svg.fonttype": "path",
})

NAVY = "#1B365D"
TEAL = "#1E7B85"
CRIMSON = "#B83A2D"
AMBER = "#C97A16"
SLATE = "#475569"
LIGHT_NAVY = "#EEF2F8"
LIGHT_TEAL = "#EAF6F7"
LIGHT_CRIMSON = "#FDF1F0"
LIGHT_AMBER = "#FEF7EB"
LIGHT_GRAY = "#F8FAFC"
BORDER_GRAY = "#CBD5E1"


def draw_box(ax, x, y, w, h, fc="white", ec=BORDER_GRAY, lw=1.0, radius=0.015, zorder=2):
    patch = FancyBboxPatch(
        (x, y), w, h,
        boxstyle=f"round,pad=0.004,rounding_size={radius}",
        facecolor=fc, edgecolor=ec, linewidth=lw, zorder=zorder
    )
    ax.add_patch(patch)
    return patch


def make_fig1():
    """Fig 1: Lambda-Triality Unification Theorem across Pillars 1, 2, and 5."""
    fig, ax = plt.subplots(figsize=(10.2, 5.4))
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")

    # Title bar
    ax.text(
        0.5, 0.968,
        r"$\Lambda$-Triality Unification Theorem  (lambda_triality_unification)",
        ha="center", va="center", fontsize=12.5, fontweight="bold", color=NAVY
    )
    ax.text(
        0.5, 0.927,
        r"Simultaneous three-pillar phase transition governed by $\mathrm{sgn}(\Lambda)$ across both $(+,-,-,-)$ and $(-,+,+,+)$ signatures",
        ha="center", va="center", fontsize=8.8, color=SLATE
    )

    # Top Lambda-axis strip
    axis_y = 0.855
    ax.annotate(
        "", xy=(0.965, axis_y), xytext=(0.155, axis_y),
        arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=1.6, mutation_scale=13),
        zorder=4
    )
    # Regime shading along axis
    ax.plot([0.165, 0.425], [axis_y, axis_y], color=NAVY, lw=4.5, alpha=0.25, zorder=3)
    ax.plot([0.685, 0.950], [axis_y, axis_y], color=TEAL, lw=4.5, alpha=0.35, zorder=3)
    ax.scatter([0.555], [axis_y], s=75, color=AMBER, edgecolor=NAVY, linewidth=1.2, zorder=5)

    # Column geometry
    label_x, label_w = 0.015, 0.135
    col_x = [0.165, 0.435, 0.705]
    col_w = 0.252
    col_headers = [
        (r"$\Lambda < 0$  (AdS / Witten String)", NAVY, LIGHT_NAVY),
        (r"$\Lambda = 0$  (Flat / Pre-1998 Googly)", AMBER, LIGHT_AMBER),
        (r"$\Lambda > 0$  (Unique CCC + Palatial)", TEAL, LIGHT_TEAL),
    ]
    for cx, (title, color, fill) in zip(col_x, col_headers):
        draw_box(ax, cx, 0.775, col_w, 0.055, fc=fill, ec=color, lw=1.3, radius=0.012)
        ax.text(cx + col_w / 2, 0.802, title, ha="center", va="center",
                fontsize=8.8, fontweight="bold", color=color, zorder=5)

    # Highlight badge for unique Lambda > 0 regime
    draw_box(ax, 0.705, 0.868, col_w, 0.036, fc=TEAL, ec=TEAL, lw=0.8, radius=0.008)
    ax.text(0.705 + col_w / 2, 0.886,
            r"Unique: $\mathcal{I}^+$ spacelike $\wedge$ $\det I(\Lambda)\neq 0$",
            ha="center", va="center", fontsize=7.6, fontweight="bold", color="white", zorder=6)

    # Row geometry
    rows = [
        (0.515, 0.235, "Pillar 1\nConformal\nGeometry &\nCCC", NAVY),
        (0.260, 0.235, "Pillar 5\nTwistor Space\n& Infinity\nTwistor", TEAL),
        (0.025, 0.215, "Pillar 2\nSingularities\n1965 vs.\nHP 1970", CRIMSON),
    ]
    for ry, rh, rlabel, rcol in rows:
        draw_box(ax, label_x, ry, label_w, rh, fc=LIGHT_GRAY, ec=rcol, lw=1.2, radius=0.012)
        ax.text(label_x + label_w / 2, ry + rh / 2, rlabel,
                ha="center", va="center", fontsize=8.4, fontweight="bold", color=rcol)

    # --- ROW 1: Pillar 1 (Conformal diagrams + scri+ causal type) ---
    ry1, rh1 = 0.515, 0.235
    # Col 0: Lambda < 0 (AdS vertical strip, timelike scri)
    cx = col_x[0]
    draw_box(ax, cx, ry1, col_w, rh1, fc="white", ec=BORDER_GRAY, lw=1.0)
    # Mini Penrose diagram on left side of cell
    dx, dy, dw, dh = cx + 0.020, ry1 + 0.055, 0.062, 0.135
    rect = patches.Rectangle((dx, dy), dw, dh, facecolor=LIGHT_NAVY, edgecolor="none", zorder=3)
    ax.add_patch(rect)
    ax.plot([dx, dx], [dy, dy + dh], color=SLATE, lw=1.1, ls="--", zorder=4)
    ax.plot([dx + dw, dx + dw], [dy, dy + dh], color=CRIMSON, lw=2.4, zorder=5)
    ax.text(dx + dw + 0.008, dy + dh * 0.55, r"$\mathcal{I}$", fontsize=8.5, color=CRIMSON, fontweight="bold")
    ax.text(dx + dw / 2, dy - 0.022, "AdS strip", ha="center", fontsize=7.0, color=SLATE)
    ax.text(cx + 0.112, ry1 + 0.185, r"$\mathcal{I}^+$ is timelike", ha="left", va="center",
            fontsize=8.6, fontweight="bold", color=NAVY)
    ax.text(cx + 0.112, ry1 + 0.130, r"$|\nabla\Omega|^2 = -\Lambda/3$ ($-,+,+,+$)", ha="left", va="center",
            fontsize=7.3, color=SLATE)
    ax.text(cx + 0.112, ry1 + 0.078, "Obstructs spacelike\nCCC aeon crossover", ha="left", va="center",
            fontsize=7.4, color=CRIMSON)

    # Col 1: Lambda = 0 (Minkowski diamond, null scri)
    cx = col_x[1]
    draw_box(ax, cx, ry1, col_w, rh1, fc="white", ec=BORDER_GRAY, lw=1.0)
    mx, my, mr = cx + 0.052, ry1 + 0.122, 0.054
    diamond = patches.Polygon(
        [(mx, my + mr * 1.25), (mx + mr * 0.85, my), (mx, my - mr * 1.25), (mx - mr * 0.85, my)],
        closed=True, facecolor=LIGHT_AMBER, edgecolor="none", zorder=3
    )
    ax.add_patch(diamond)
    ax.plot([mx - mr * 0.85, mx, mx + mr * 0.85], [my, my - mr * 1.25, my], color=SLATE, lw=1.0, zorder=4)
    ax.plot([mx - mr * 0.85, mx, mx + mr * 0.85], [my, my + mr * 1.25, my], color=AMBER, lw=2.3, zorder=5)
    ax.text(mx + mr * 0.55, my + mr * 0.85, r"$\mathcal{I}^+$", fontsize=8.5, color=AMBER, fontweight="bold")
    ax.text(mx, ry1 + 0.033, "Flat diamond", ha="center", fontsize=7.0, color=SLATE)
    ax.text(cx + 0.112, ry1 + 0.185, r"$\mathcal{I}^+$ is null", ha="left", va="center",
            fontsize=8.6, fontweight="bold", color=AMBER)
    ax.text(cx + 0.112, ry1 + 0.130, r"$|\nabla\Omega|^2 = 0$ at $\Omega=0$", ha="left", va="center",
            fontsize=7.3, color=SLATE)
    ax.text(cx + 0.112, ry1 + 0.078, "Asymptotically flat;\npre-1998 googly target", ha="left", va="center",
            fontsize=7.4, color=SLATE)

    # Col 2: Lambda > 0 (de Sitter square, spacelike scri+)
    cx = col_x[2]
    draw_box(ax, cx, ry1, col_w, rh1, fc=LIGHT_TEAL, ec=TEAL, lw=1.4)
    dx, dy, dw, dh = cx + 0.018, ry1 + 0.062, 0.072, 0.118
    rect = patches.Rectangle((dx, dy), dw, dh, facecolor="white", edgecolor=SLATE, lw=0.9, zorder=3)
    ax.add_patch(rect)
    ax.plot([dx, dx + dw], [dy + dh, dy + dh], color=TEAL, lw=2.6, zorder=5)
    ax.plot([dx, dx + dw], [dy, dy], color=NAVY, lw=1.6, ls=":", zorder=5)
    ax.text(dx + dw / 2, dy + dh + 0.018, r"$\mathcal{I}^+$ (spacelike)", ha="center", fontsize=7.2, color=TEAL, fontweight="bold")
    ax.text(dx + dw / 2, dy - 0.022, r"$\mathcal{I}^-$ / Big Bang", ha="center", fontsize=6.8, color=SLATE)
    ax.text(cx + 0.105, ry1 + 0.185, r"$\mathcal{I}^+$ is spacelike", ha="left", va="center",
            fontsize=8.6, fontweight="bold", color=TEAL)
    ax.text(cx + 0.105, ry1 + 0.128, r"Tod crossover $\hat{\Omega}\check{\Omega}=-1$", ha="left", va="center",
            fontsize=7.3, color=NAVY)
    ax.text(cx + 0.105, ry1 + 0.072, "Enables smooth CCC\naeon-to-aeon gluing", ha="left", va="center",
            fontsize=7.4, color=TEAL, fontweight="bold")

    # --- ROW 2: Pillar 5 (Infinity Twistor & Poisson Algebra) ---
    ry2, rh2 = 0.260, 0.235
    r2_cells = [
        (col_x[0], "white", BORDER_GRAY, 1.0, NAVY,
         r"$\mathrm{rank}\, I_{\alpha\beta}(\Lambda) = 4$",
         r"$\det I = (\Lambda/6)^2 > 0$  (invertible)" + "\n"
         r"Non-degenerate symplectic on $\mathbb{T}$" + "\n"
         r"Poisson center collapsed: $Z = \mathbb{C}$" + "\n"
         r"$\mathcal{O}(2)$ graviton algebra closed"),
        (col_x[1], "white", BORDER_GRAY, 1.0, AMBER,
         r"$\mathrm{rank}\, I_{\alpha\beta}(0) = 2$  (degenerate)",
         r"$\det I = 0$,  $I_{\alpha\gamma}I^{\gamma\beta} = 0$" + "\n"
         r"$\ker I = \{Z : \pi_{A'}=0\}$" + "\n"
         r"Casimir jump: $Z = \mathbb{C}[\pi_{A'}]$ (X 2)" + "\n"
         r"$\Lambda\to 0$ contraction $\to w_{1+\infty}$"),
        (col_x[2], LIGHT_TEAL, TEAL, 1.4, TEAL,
         r"$\mathrm{rank}\, I_{\alpha\beta}(\Lambda) = 4$  (Palatial)",
         r"$\det I = (\Lambda/6)^2 > 0$  (invertible)" + "\n"
         r"Non-degenerate symplectic on $\mathbb{T}$" + "\n"
         r"Poisson center collapsed: $Z = \mathbb{C}$" + "\n"
         r"$I_{\alpha\gamma}I^{\gamma\beta}=(\Lambda/6)\delta_\alpha^\beta$; $\mathcal{O}(2)$ closed"),
    ]
    for cx, fc, ec, lw, hcol, head, body in r2_cells:
        draw_box(ax, cx, ry2, col_w, rh2, fc=fc, ec=ec, lw=lw)
        ax.text(cx + col_w / 2, ry2 + rh2 - 0.036, head, ha="center", va="center",
                fontsize=8.6, fontweight="bold", color=hcol)
        ax.text(cx + 0.015, ry2 + 0.095, body, ha="left", va="center",
                fontsize=7.6, linespacing=1.42, color="#1E293B")

    # --- ROW 3: Pillar 2 (Singularity Theorems 1965 vs 1970) ---
    ry3, rh3 = 0.025, 0.215
    r3_cells = [
        (col_x[0], "white", BORDER_GRAY, 1.0, NAVY,
         "Vacuum: NCC holds, SEC holds",
         r"$R_{ab}v^a v^b = \Lambda\eta(v,v) \geq 0$ ($\Lambda < 0$)" + "\n"
         "Both Penrose (1965) NCC &\n"
         "Hawking–Penrose (1970) SEC\n"
         "satisfied on AdS vacuum"),
        (col_x[1], "white", BORDER_GRAY, 1.0, AMBER,
         r"pp-Wave: NCC & SEC, $\neg$Generic",
         "Minkowski satisfies NCC & SEC.\n"
         r"Petrov type N pp-wave ($\mathrm{Ric}=0$," + "\n"
         r"$\mathrm{Riem}\neq 0$) satisfies NCC & SEC" + "\n"
         "but violates 1970 Generic Cond."),
        (col_x[2], LIGHT_TEAL, TEAL, 1.4, CRIMSON,
         "dS Vacuum: NCC holds, SEC fails",
         r"deSitterRiem $\Lambda$ satisfies NCC" + "\n"
         r"($R_{ab}k^a k^b = 0 \geq 0$) while" + "\n"
         r"strictly violating SEC ($\Lambda > 0$):" + "\n"
         "Separates 1965 vs. 1970 curvature"),
    ]
    for cx, fc, ec, lw, hcol, head, body in r3_cells:
        draw_box(ax, cx, ry3, col_w, rh3, fc=fc, ec=ec, lw=lw)
        ax.text(cx + col_w / 2, ry3 + rh3 - 0.032, head, ha="center", va="center",
                fontsize=8.3, fontweight="bold", color=hcol)
        ax.text(cx + 0.015, ry3 + 0.085, body, ha="left", va="center",
                fontsize=7.5, linespacing=1.38, color="#1E293B")

    plt.subplots_adjust(left=0.01, right=0.99, top=0.99, bottom=0.01)
    for ext in ("pdf", "svg"):
        fig.savefig(os.path.join(OUT_DIR, f"fig1_lambda_triality.{ext}"), bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    """Fig 2: 3-Tier de Sitter Dirac Conformal Mass & Phase Decay Diagram."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.35), gridspec_kw={"wspace": 0.25})

    # Parameter setup: H = 1, eta_0 = e^{-2} (~0.1353) so ln(1/eta_0) = 2
    H = 1.0
    eta0 = np.exp(-2.0)
    # x = log10(1 / (-eta)) from log10(1/eta0) = 2/ln(10) ~ 0.8686 up to 8.0
    x_min = np.log10(1.0 / eta0)
    x = np.linspace(x_min, 8.0, 600)
    neg_eta = 10.0 ** (-x)
    abs_ln = np.log(1.0 / neg_eta)  # = x * ln(10), >= 2.0
    delta = 0.5

    # Panel A: Effective Conformal Mass m_conf(eta) = m(eta) / (H * (-eta))
    mconf_const = 1.0 / (H * neg_eta)
    mconf_log = (1.0 / abs_ln) / (H * neg_eta)
    mconf_superlog = (1.0 / (abs_ln ** (1.0 + delta))) / (H * neg_eta)
    mconf_fast = (neg_eta ** 1.35) / (H * neg_eta)  # = (-eta)^0.35 -> 0

    ax1.semilogy(x, mconf_const, color=CRIMSON, lw=2.2, label=r"Constant $m>0$")
    ax1.semilogy(x, mconf_log, color=AMBER, lw=2.1, ls="--", label=r"Tier 1: $c/|\ln(-\eta)|$")
    ax1.semilogy(x, mconf_superlog, color=TEAL, lw=2.3, ls="-.", label=r"Tier 2: $c/|\ln(-\eta)|^{1+\delta}$ ($\delta=\frac{1}{2}$)")
    ax1.semilogy(x, mconf_fast, color=NAVY, lw=2.3, label=r"Tier 3: $(-\eta)^{1.35} = o(e^{-Ht})$")

    ax1.axhline(1.0, color=SLATE, lw=0.8, ls=":", alpha=0.7)
    ax1.fill_between(x, 1e-4, 1e0, color=LIGHT_NAVY, alpha=0.45, zorder=0)
    ax1.text(2.6, 2.2e-3, r"Vanishing regime ($\hat{m}\to 0$)" + "\n" + r"iff $m(\eta)/(-\eta)\to 0$",
             fontsize=7.6, color=NAVY, ha="center", va="center",
             bbox=dict(boxstyle="round,pad=0.3", fc="white", ec=NAVY, lw=0.85, alpha=0.95))
    ax1.text(5.85, 2.8e1, r"Diverging mass ($\hat{m}\to +\infty$)" + "\n" + "Constant, Tier 1, & Tier 2",
             fontsize=7.5, color=CRIMSON, fontweight="bold", ha="center", va="center",
             bbox=dict(boxstyle="round,pad=0.28", fc=LIGHT_CRIMSON, ec=CRIMSON, lw=0.8, alpha=0.95))

    ax1.set_xlim(x_min, 8.0)
    ax1.set_ylim(3e-4, 3e8)
    ax1.set_xlabel(r"Approach to de Sitter $\mathcal{I}^+$:  $\log_{10}(1/(-\eta))$", fontsize=9.2)
    ax1.set_ylabel(r"Effective conformal mass  $\hat{m}(\eta) = m(\eta)/(-H\eta)$", fontsize=9.2)
    ax1.set_title(r"(a) Conformal Mass $\hat{m}(\eta)$ as $\eta \to 0^-$", fontsize=10.2, fontweight="bold", color=NAVY, pad=8)
    ax1.grid(True, which="major", ls=":", lw=0.6, color="#CBD5E1")
    ax1.legend(loc="upper left", fontsize=7.4, frameon=True, facecolor="white", edgecolor=BORDER_GRAY)

    # Panel B: Accumulated Conformal Phase Delta Phi(eps) = int_{-eta0}^{-eps} m_conf(eta) d eta
    ln0 = np.log(1.0 / eta0)  # 2.0
    phi_const = (1.0 / H) * (abs_ln - ln0)
    phi_log = (1.0 / H) * (np.log(abs_ln) - np.log(ln0))
    phi_superlog = (1.0 / (H * delta)) * (ln0 ** (-delta) - abs_ln ** (-delta))
    phi_superlog_asym = (1.0 / (H * delta)) * (ln0 ** (-delta))
    # For m(eta) = (-eta)^1.35, m_conf = (-eta)^0.35, integral from -eta0 to -eps is (eta0^1.35 - eps^1.35)/1.35
    phi_fast = (eta0 ** 1.35 - neg_eta ** 1.35) / (1.35 * H)

    ax2.plot(x, phi_const, color=CRIMSON, lw=2.2, label=r"Constant $m$: $\frac{m}{H}\ln(\eta_0/\varepsilon)\to\infty$")
    ax2.plot(x, phi_log, color=AMBER, lw=2.1, ls="--", label=r"Tier 1: $\frac{c}{H}\ln\!\frac{\ln(1/\varepsilon)}{\ln(1/\eta_0)}\to\infty$")
    ax2.plot(x, phi_superlog, color=TEAL, lw=2.3, ls="-.", label=r"Tier 2: finite $\frac{c}{H\delta}(\ln\frac{1}{\eta_0})^{-\delta}$")
    ax2.plot(x, phi_fast, color=NAVY, lw=2.3, label=r"Tier 3: finite phase & $\hat{m}\to 0$")
    ax2.axhline(phi_superlog_asym, color=TEAL, lw=1.0, ls=":", alpha=0.85)

    # Annotate intermediate Tier 2 regime cleanly in open whitespace
    idx_pt = int(len(x) * 0.52)
    ax2.annotate(
        "Intermediate Tier 2:\nfinite phase, yet\n" + r"$\hat{m}(\eta)\to +\infty$!",
        xy=(x[idx_pt], phi_superlog[idx_pt]), xytext=(3.85, 4.3),
        fontsize=7.6, color=TEAL, fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.3", fc=LIGHT_TEAL, ec=TEAL, lw=0.9),
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.3, connectionstyle="arc3,rad=0.15")
    )
    ax2.text(
        7.82, 7.6,
        "Big Bang asymmetry:\n" + r"$\Omega_{\mathrm{BB}}=a^{-1}\to\infty$" + "\n" + r"$\Rightarrow \hat{m}=ma\to 0$",
        ha="right", va="center", fontsize=7.4, color=NAVY,
        bbox=dict(boxstyle="round,pad=0.32", fc=LIGHT_GRAY, ec=NAVY, lw=0.85)
    )

    ax2.set_xlim(x_min, 8.0)
    ax2.set_ylim(-0.3, 14.5)
    ax2.set_xlabel(r"Cutoff toward $\mathcal{I}^+$:  $\log_{10}(1/\varepsilon)$", fontsize=9.2)
    ax2.set_ylabel(r"Accumulated conformal phase  $\Delta\Phi(\varepsilon) = \int_{-\eta_0}^{-\varepsilon}\!\hat{m}\,d\eta$", fontsize=9.2)
    ax2.set_title(r"(b) Accumulated Phase $\Delta\Phi(\varepsilon)$ as $\varepsilon \to 0^+$", fontsize=10.2, fontweight="bold", color=NAVY, pad=8)
    ax2.grid(True, which="major", ls=":", lw=0.6, color="#CBD5E1")
    ax2.legend(loc="upper left", fontsize=7.2, labelspacing=0.55, frameon=True, facecolor="white", edgecolor=BORDER_GRAY)

    fig.suptitle(
        r"Three-Tier de Sitter Dirac Conformal Mass & Phase Obstruction  (DiracZigZagScaling.lean, $H=1$, $\eta_0=e^{-2}$)",
        fontsize=11.0, fontweight="bold", color=NAVY, y=1.01
    )
    fig.subplots_adjust(left=0.07, right=0.98, top=0.87, bottom=0.13, wspace=0.25)
    for ext in ("pdf", "svg"):
        fig.savefig(os.path.join(OUT_DIR, f"fig2_ccc_dirac_thresholds.{ext}"), bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    """Fig 3: Two-Realities Past-Light-Cone Boundary + CCC-OR Thermodynamic Trilemma."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.95), gridspec_kw={"width_ratios": [1.08, 1.0], "wspace": 0.08})

    # ================= PANEL A: Past-Light-Cone Causal Boundary =================
    ax1.set_xlim(0, 1)
    ax1.set_ylim(0, 1)
    ax1.axis("off")

    draw_box(ax1, 0.01, 0.015, 0.98, 0.965, fc="#FCFDFE", ec=BORDER_GRAY, lw=1.0, radius=0.015)
    ax1.text(0.50, 0.945, "(a) Two-Realities Past-Light-Cone Causal Boundary",
             ha="center", va="center", fontsize=10.0, fontweight="bold", color=NAVY)

    # Top sub-panel: 2-Party EPR Singlet Consistency
    draw_box(ax1, 0.04, 0.485, 0.92, 0.425, fc=LIGHT_TEAL, ec=TEAL, lw=1.2, radius=0.012)
    ax1.text(0.50, 0.880, "CONSISTENT: 2-Party EPR Singlet  (TwoRealitiesAndEPR.lean)",
             ha="center", va="center", fontsize=8.3, fontweight="bold", color=TEAL)

    # Spacetime diagram inside top sub-panel
    ox, oy = 0.36, 0.545
    ax_pt, ay_pt = 0.16, 0.755
    bx_pt, by_pt = 0.56, 0.755

    # Future classical cones J+(M_A), J+(M_B)
    for px, py, lbl in [(ax_pt, ay_pt, r"$M_A$"), (bx_pt, by_pt, r"$M_B$")]:
        cone_f = patches.Polygon(
            [(px, py), (px - 0.085, py + 0.095), (px + 0.085, py + 0.095)],
            closed=True, facecolor="#D1FAE5", edgecolor=TEAL, lw=0.8, alpha=0.85, zorder=3
        )
        ax1.add_patch(cone_f)
        ax1.text(px, py + 0.062, "Classical\n" + r"$J^+$", ha="center", va="center", fontsize=6.4, color=TEAL, fontweight="bold")
        ax1.scatter([px], [py], s=42, color=NAVY, zorder=6)
        ax1.text(px + (0.052 if px < 0.3 else -0.052), py - 0.015, lbl, ha="center", va="center",
                 fontsize=8.2, fontweight="bold", color=NAVY)

    # Worldlines / past light cone rays from M_A and M_B back to O
    ax1.annotate("", xy=(ox - 0.008, oy + 0.008), xytext=(ax_pt + 0.008, ay_pt - 0.008),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.8), zorder=5)
    ax1.annotate("", xy=(ox + 0.008, oy + 0.008), xytext=(bx_pt - 0.008, by_pt - 0.008),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.8), zorder=5)
    ax1.scatter([ox], [oy], s=48, color=CRIMSON, zorder=6)
    ax1.text(ox, oy - 0.032, r"Source $O$ ($|\Psi^-\rangle$)", ha="center", va="center", fontsize=7.6, fontweight="bold", color=CRIMSON)
    ax1.text(0.215, 0.640, r"$\partial^- J^-(M_A)$", ha="center", va="center", fontsize=7.1, color=TEAL, rotation=-43)
    ax1.text(0.505, 0.640, r"$\partial^- J^-(M_B)$", ha="center", va="center", fontsize=7.1, color=TEAL, rotation=43)

    # Spacelike separation indicator
    ax1.plot([ax_pt + 0.02, bx_pt - 0.02], [ay_pt, by_pt], color=SLATE, lw=0.9, ls=":", zorder=4)
    ax1.text(0.36, 0.775, "spacelike", ha="center", va="center", fontsize=6.9, color=SLATE, style="italic")

    # Summary bullets on right of top sub-panel
    draw_box(ax1, 0.655, 0.525, 0.280, 0.315, fc="white", ec=TEAL, lw=0.9, radius=0.010)
    ax1.text(0.672, 0.682,
             "Pure rank-1 rays\n(purity = 1)\n\n"
             "Lorentz-order\ninvariant Born\nprobabilities\n\n"
             "Strict no-signaling\n" + r"$P(b|\hat{n}_A,\hat{n}_B)=\frac{1}{2}$",
             ha="left", va="center", fontsize=7.1, linespacing=1.22, color=NAVY)

    # Bottom sub-panel: Sharp Obstructions (GHZ-3 + Hardy-2 / Myrvold)
    draw_box(ax1, 0.04, 0.045, 0.92, 0.405, fc=LIGHT_CRIMSON, ec=CRIMSON, lw=1.2, radius=0.012)
    ax1.text(0.50, 0.420, "STRICT OBSTRUCTION BEYOND EPR-2  (GHZHardyObstruction.lean)",
             ha="center", va="center", fontsize=8.1, fontweight="bold", color=CRIMSON)

    # Two side-by-side obstruction boxes
    draw_box(ax1, 0.065, 0.175, 0.420, 0.212, fc="white", ec=CRIMSON, lw=0.95, radius=0.010)
    ax1.text(0.275, 0.362, "3-Party GHZ State", ha="center", va="center", fontsize=8.0, fontweight="bold", color=CRIMSON)
    ax1.text(0.082, 0.266,
             r"After $M_A$: $\rho_B = \rho_C = \frac{1}{2} I_2$" + "\n"
             r"Purity $= \frac{1}{2} < 1$: no single-qubit" + "\n"
             "pure ray exists + GHZ $(X,Y)$\n"
             "contextuality contradiction",
             ha="left", va="center", fontsize=7.0, linespacing=1.28, color="#1E293B")

    draw_box(ax1, 0.515, 0.175, 0.420, 0.212, fc="white", ec=CRIMSON, lw=0.95, radius=0.010)
    ax1.text(0.725, 0.362, "2-Party Hardy / Myrvold", ha="center", va="center", fontsize=8.0, fontweight="bold", color=CRIMSON)
    ax1.text(0.532, 0.266,
             r"Non-maximally entangled $|\psi_H\rangle$:" + "\n"
             r"Boosted hyperplanes clash on" + "\n"
             r"4 Hardy conditions $\Rightarrow$" + "\n"
             r"LorentzSingleWing $\to$ False",
             ha="left", va="center", fontsize=7.0, linespacing=1.28, color="#1E293B")

    # Upgrade banner at bottom (2 clean lines, fits comfortably inside box)
    draw_box(ax1, 0.065, 0.064, 0.870, 0.086, fc=NAVY, ec=NAVY, lw=0.8, radius=0.010)
    ax1.text(0.50, 0.107,
             "Required Upgrade: Multi-Flash / Two-Time Ontology\n(algebraic Hardy consistency: joint_flash_hardy_consistent)",
             ha="center", va="center", fontsize=7.2, fontweight="bold", linespacing=1.30, color="white")

    # ================= PANEL B: CCC-OR Thermodynamic Trilemma =================
    ax2.set_xlim(0, 1)
    ax2.set_ylim(0, 1)
    ax2.axis("off")

    draw_box(ax2, 0.01, 0.015, 0.98, 0.965, fc="#FCFDFE", ec=BORDER_GRAY, lw=1.0, radius=0.015)
    ax2.text(0.50, 0.945, "(b) CCC–OR Thermodynamic Trilemma",
             ha="center", va="center", fontsize=10.0, fontweight="bold", color=NAVY)
    ax2.text(0.50, 0.903, r"ccc_collapse_thermodynamic_trilemma (Pillars 1 $\times$ 3)",
             ha="center", va="center", fontsize=7.9, color=SLATE)

    # Triangle edges connecting 3 constraint vertices
    v_top = (0.50, 0.72)
    v_bl = (0.24, 0.25)
    v_br = (0.76, 0.25)
    tri = patches.Polygon([v_top, v_bl, v_br], closed=True, facecolor="#F1F5F9",
                          edgecolor=NAVY, lw=1.8, ls="--", zorder=2)
    ax2.add_patch(tri)

    # Center synthesis callout inside triangle
    draw_box(ax2, 0.305, 0.365, 0.390, 0.190, fc="white", ec=NAVY, lw=1.3, radius=0.014, zorder=4)
    ax2.text(0.50, 0.460,
             "Consistent CCC + OR\nCompletion Requires:\n"
             "1. Non-Markovian OR\n"
             "2. Joint-Flash Ontology\n"
             r"3. $\mathcal{I}^+$ Mass-Scaling Law",
             ha="center", va="center", fontsize=7.3, fontweight="bold", linespacing=1.28, color=NAVY, zorder=5)

    # Vertex 1: Top (Markovian Heating)
    draw_box(ax2, 0.13, 0.680, 0.74, 0.190, fc=LIGHT_AMBER, ec=AMBER, lw=1.3, radius=0.012, zorder=5)
    ax2.text(0.50, 0.838, "(i) Markovian Spatial-Collapse Heating No-Go",
             ha="center", va="center", fontsize=8.3, fontweight="bold", color=AMBER, zorder=6)
    ax2.text(0.50, 0.748,
             r"Hermitian Lindblad: $d\langle H\rangle/dt > 0$ on passive/Gibbs states" + "\n"
             "Weyl canonical witness vs. finite-dim trace obstruction\n"
             r"+ 3-site cyclic kinetic ring $\Rightarrow$ obstructs cold vacuum at $\mathcal{I}^+$",
             ha="center", va="center", fontsize=7.0, linespacing=1.30, color="#1E293B", zorder=6)

    # Vertex 2: Bottom-Left (Single-Ray PLC Breakdown)
    draw_box(ax2, 0.04, 0.050, 0.44, 0.230, fc=LIGHT_CRIMSON, ec=CRIMSON, lw=1.3, radius=0.012, zorder=5)
    ax2.text(0.26, 0.246, "(ii) Single-Ray PLC Failure",
             ha="center", va="center", fontsize=8.0, fontweight="bold", color=CRIMSON, zorder=6)
    ax2.text(0.26, 0.140,
             "EPR-2 consistent (purity 1),\n"
             "yet GHZ-3 (purity 1/2) &\n"
             "Hardy-2/Myrvold fail strictly;\n"
             "forces joint-flash ontology",
             ha="center", va="center", fontsize=7.0, linespacing=1.30, color="#1E293B", zorder=6)

    # Vertex 3: Bottom-Right (de Sitter Dirac Divergence)
    draw_box(ax2, 0.52, 0.050, 0.44, 0.230, fc=LIGHT_NAVY, ec=NAVY, lw=1.3, radius=0.012, zorder=5)
    ax2.text(0.74, 0.246, r"(iii) dS $\mathcal{I}^+$ Dirac Divergence",
             ha="center", va="center", fontsize=8.0, fontweight="bold", color=NAVY, zorder=6)
    ax2.text(0.74, 0.140,
             r"Constant $m>0$: $\hat{m},\Delta\Phi\to+\infty$;" + "\n"
             r"log decay still diverges;" + "\n"
             r"$\hat{m}\to 0 \Leftrightarrow m(\eta)=o(e^{-Ht})$" + "\n"
             "3 thresholds (arXiv:2503.24263)",
             ha="center", va="center", fontsize=7.0, linespacing=1.30, color="#1E293B", zorder=6)

    plt.subplots_adjust(left=0.01, right=0.99, top=0.98, bottom=0.01)
    for ext in ("pdf", "svg"):
        fig.savefig(os.path.join(OUT_DIR, f"fig3_two_realities_boundary.{ext}"), bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated all 3 vector figures (PDF + SVG) in", OUT_DIR)
