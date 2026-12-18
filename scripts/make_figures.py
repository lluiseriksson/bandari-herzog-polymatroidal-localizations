#!/usr/bin/env python3
"""
make_figures.py
Generate 2 publication-grade 300-DPI figures for:
  "Monomial Localizations and Polymatroidal Ideals: Complete Resolution of the
   Bandari-Herzog Conjecture" (Lluis Eriksson)

All data are computed via exact integer/mpmath routines from verify_zero_float.py.
"""

import os
import sys
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))
import verify_zero_float as vzf

FIG_DIR = os.path.join(REPO_ROOT, "paper", "figures")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.8,
})


def make_fig1():
    """
    Figure 1: Exact graded Betti profiles of the two all-dimension sharpness families.
      (a) Family A (I_n, n = 3, 4, 5): linear strand beta_{i, n+i} vs isolated
          top-homological-degree hollow-simplex obstruction beta_{n-1, 2n} = 1.
      (b) Family B (L_n, n = 4, 5, 6, 7, 8): purely 3-linear Betti profiles despite
          non-polymatroidality (and codimension-2 single-degree failure).
    """
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), dpi=300)

    # Panel (a): Family A exact linear Betti numbers (log10 via mpmath) + isolated nonlinear marker
    colors_A = {3: "#1f77b4", 4: "#d62728", 5: "#2ca02c"}
    markers_A = {3: "o", 4: "s", 5: "^"}
    for n in [3, 4, 5]:
        xs = list(range(n))
        ys = []
        for i in xs:
            val = vzf.comb_int(n + i - 1, i) * vzf.comb_int(2 * n - 1, n + i) - vzf.comb_int(n, i)
            ys.append(float(mp.mpf(val)))
        ax1.plot(xs, ys, marker=markers_A[n], color=colors_A[n], linewidth=1.8, markersize=6,
                 label=rf"$I_{n}$ linear strand $\beta_{{i,{n}+i}}$")
        # Plot isolated top nonlinear Betti number beta_{n-1, 2n} = 1
        ax1.scatter([n - 1], [1.0], marker="*", s=160, color=colors_A[n], edgecolor="black",
                    linewidth=0.7, zorder=6)

    ax1.scatter([], [], marker="*", s=140, color="gray", edgecolor="black", linewidth=0.7,
                label=r"Isolated obstruction $\beta_{n-1,2n}(I_n)=1$")
    ax1.set_yscale("log")
    ax1.set_ylim(0.55, 14000)
    ax1.set_xticks([0, 1, 2, 3, 4])
    ax1.set_xlabel(r"Homological degree $i$")
    ax1.set_ylabel(r"Exact Betti number $\beta_{i,j}$ (log scale)")
    ax1.set_title(r"(a) Family A ($I_n$): $(n{-}2)$-linear, top obstruction only")
    ax1.grid(True, which="major", linestyle="--", alpha=0.35)
    ax1.legend(loc="upper center", frameon=True, framealpha=0.95, ncol=2, fontsize=7.6)
    ax1.annotate(r"$\beta_{2,6}=1$", xy=(2, 1.0), xytext=(1.55, 1.9),
                 arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=0.9), fontsize=8.5, color="#1f77b4")
    ax1.annotate(r"$\beta_{3,8}=1$", xy=(3, 1.0), xytext=(2.62, 2.3),
                 arrowprops=dict(arrowstyle="->", color="#d62728", lw=0.9), fontsize=8.5, color="#d62728")
    ax1.annotate(r"$\beta_{4,10}=1$", xy=(4, 1.0), xytext=(3.42, 2.8),
                 arrowprops=dict(arrowstyle="->", color="#2ca02c", lw=0.9), fontsize=8.5, color="#2ca02c")

    # Panel (b): Family B exact 3-linear Betti profiles for n = 4..8
    colors_B = {4: "#1f77b4", 5: "#ff7f0e", 6: "#2ca02c", 7: "#9467bd", 8: "#d62728"}
    markers_B = {4: "o", 5: "s", 6: "^", 7: "D", 8: "v"}
    for n in [4, 5, 6, 7, 8]:
        order = vzf.build_family_B_ordered(n)
        ok, counts = vzf.has_linear_quotients_in_order(order)
        assert ok
        xs = list(range(n))
        ys = [float(mp.mpf(sum(vzf.comb_int(c, i) for c in counts))) for i in xs]
        ax2.plot(xs, ys, marker=markers_B[n], color=colors_B[n], linewidth=1.7, markersize=5.5,
                 label=rf"$L_{n}$ ($|G|={len(order)}$, 3-linear)")

    ax2.set_yscale("log")
    ax2.set_ylim(0.65, 25000)
    ax2.set_xticks(list(range(8)))
    ax2.set_xlabel(r"Homological degree $i$")
    ax2.set_ylabel(r"Exact linear Betti number $\beta_{i,3+i}(L_n)$")
    ax2.set_title(r"(b) Family B ($L_n$): 3-linear & codim-1 linear, non-polymatroidal")
    ax2.grid(True, which="major", linestyle="--", alpha=0.35)
    ax2.legend(loc="upper center", frameon=True, framealpha=0.95, ncol=2, fontsize=7.6)

    fig.tight_layout(pad=1.2)
    out = os.path.join(FIG_DIR, "fig1_sharpness_betti.png")
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2():
    """
    Figure 2: Exact Monomial-Localization Lattice Diagnostics across all 2^n - 1
    nonempty monomial primes P = p_A for three canonical n = 4 ideals:
      (1) Transversal polymatroid B (passes every prime P),
      (2) Family A ideal I_4 (passes all 14 proper primes, fails solely top-syzygy at m),
      (3) Family B ideal L_4 = BH Ex. 2.10(b) (passes m and all 4 codim-1 primes,
          fails single-degree generation at codim-2 prime p_{1,3}).
    """
    # Exact status codes:
    #   2 = Polymatroidal (linear resolution + single degree + top syzygy vanishes)
    #   1 = Linear resolution, NOT polymatroidal (passes linear res at P, fails deeper loc)
    #   0 = Fails top-syzygy saturation (single degree, nonlinear top Betti)
    #  -1 = Fails single-degree generation (mixed minimal generator degrees)
    B_poly = vzf.build_polymatroid_from_coverage(4, [({0, 1}, 1), ({1, 2}, 1), ({2, 3}, 1)])
    I4 = vzf.build_family_A(4)
    L4 = vzf.build_family_B_ordered(4)

    subsets = []
    for r in [4, 3, 2, 1]:
        for sub in __import__("itertools").combinations(range(4), r):
            subsets.append(sub)

    def subset_label(sub):
        return r"$\mathfrak{p}_{\{" + ",".join(str(i + 1) for i in sub) + r"\}}$"

    def classify(G, sub):
        loc = vzf.localize(G, list(sub))
        degs = {sum(u) for u in loc}
        if len(degs) != 1:
            return -1
        if vzf.is_polymatroidal(loc):
            return 2
        if vzf.has_linear_resolution_exact(loc, char=0):
            return 1
        return 0

    ideals = [
        (r"Polymatroid $B$ ($n=4$)", B_poly),
        (r"Family A: $I_4$ ($n=4$)", I4),
        (r"Family B: $L_4$ (Ex. 2.10b)", L4),
    ]

    matrix = [[classify(G, sub) for sub in subsets] for _, G in ideals]

    fig, ax = plt.subplots(figsize=(10.6, 3.6), dpi=300)

    palette = {
        2: "#2ca02c",   # green: polymatroidal
        1: "#1f77b4",   # blue: linear resolution (non-polymatroidal)
        0: "#ff7f0e",   # orange: single-deg, top-syzygy obstruction
        -1: "#d62728",  # red: mixed generator degrees
    }
    text_code = {2: "P", 1: "L", 0: "S", -1: "M"}

    nrows = len(ideals)
    ncols = len(subsets)
    for r in range(nrows):
        for c in range(ncols):
            val = matrix[r][c]
            rect = patches.Rectangle((c, nrows - 1 - r), 1, 1,
                                     facecolor=palette[val], edgecolor="white", linewidth=1.3, alpha=0.88)
            ax.add_patch(rect)
            ax.text(c + 0.5, nrows - 1 - r + 0.5, text_code[val],
                    ha="center", va="center", color="white", fontweight="bold", fontsize=10)

    # Vertical dividers separating codim 0, codim 1, codim 2, codim 3
    for xdiv in [1, 5, 11]:
        ax.axvline(xdiv, color="black", linewidth=1.6)

    ax.set_xlim(0, ncols)
    ax.set_ylim(0, nrows + 0.45)
    ax.set_xticks([c + 0.5 for c in range(ncols)])
    ax.set_xticklabels([subset_label(s) for s in subsets], rotation=38, ha="right", fontsize=8.2)
    ax.set_yticks([nrows - 1 - r + 0.5 for r in range(nrows)])
    ax.set_yticklabels([name for name, _ in ideals], fontsize=9.2)
    ax.tick_params(length=0)

    # Group headers above columns
    headers = [(0.5, "codim 0"), (3.0, "codim 1"), (8.0, "codim 2"), (13.0, "codim 3")]
    for xpos, htxt in headers:
        ax.text(xpos, nrows + 0.22, htxt, ha="center", va="center", fontsize=8.8, fontweight="bold")

    legend_handles = [
        patches.Patch(facecolor=palette[2], label="P: Polymatroidal"),
        patches.Patch(facecolor=palette[1], label="L: Linear res., non-polymatroidal"),
        patches.Patch(facecolor=palette[0], label=r"S: Top-syzygy obstruction ($\beta_{n-1,2n}=1$)"),
        patches.Patch(facecolor=palette[-1], label="M: Mixed generator degrees"),
    ]
    ax.legend(handles=legend_handles, loc="upper center", bbox_to_anchor=(0.5, -0.28),
              ncol=2, frameon=True, fontsize=8.5)
    ax.set_title(r"Exact Monomial-Localization Lattice Diagnostics over all $2^4 - 1 = 15$ Nonempty Primes", pad=8)

    for spine in ax.spines.values():
        spine.set_visible(False)

    fig.tight_layout()
    out = os.path.join(FIG_DIR, "fig2_localization_lattice.png")
    fig.savefig(out, dpi=300, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("FIGURES_ALL_OK")
