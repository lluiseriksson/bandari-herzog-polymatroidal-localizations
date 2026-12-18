# Complete Resolution of the Bandari-Herzog Conjecture on Monomial Localizations and Polymatroidal Ideals

**Author:** Lluis Eriksson (`editor@airr.science`)  
**License:** MIT  

## Overview

This repository accompanies the manuscript *Complete Resolution of the Bandari-Herzog Conjecture on Monomial Localizations and Polymatroidal Ideals* (`paper/main.tex`, `paper/main.pdf`), which proves unconditionally for all numbers of variables $n \ge 1$, all generator degrees $d \ge 0$, and every field $K$ regardless of characteristic:

1. **Bandari-Herzog Conjecture (Eur. J. Combin. 34, 2013, Conjecture 2.9)** and its strictly sharper top-syzygy characterization (Theorem 1.1): a nonzero monomial ideal $I \subset K[x_1,\dots,x_n]$ is polymatroidal if and only if for every nonempty monomial prime ideal $P = \mathfrak{p}_A$ ($\operatorname{ht}(P) = |A|$), the monomial localization $I(P) \subset S_A$ is generated in a single degree $d_P$ and satisfies $\beta_{|A|-1, j}^{S_A}(I(P)) = 0$ for all $j \ge d_P + |A|$ (equivalently, $I(P) = I(P)^{\mathrm{sat}}_{\ge d_P}$).
2. **Elementary Proof of the $I\mathfrak{m}^r$ Stability Theorem** (Theorem 1.2): a short, self-contained alternative proof (independent of cave-polynomial and homological-shift methods of Cid-Ruiz, Matherne, and Shapiro 2025 and Ficarra and Lu 2025) showing that if $I$ is generated in degree $d$ with $I = I^{\mathrm{sat}}_{\ge d}$ and $I\mathfrak{m}^r$ is polymatroidal for some $r \ge 1$, then $I$ is polymatroidal.
3. **Primary Intersection with Componentwise Polymatroidal Ideals** (Corollary 1.3): a direct corollary of Theorem 1.2 (also following from Ficarra and Lu 2025, Corollary 9.2) showing that if $I = J \cap Q$ is generated in degree $d$ with $I = I^{\mathrm{sat}}_{\ge d}$, $J$ is componentwise polymatroidal, and $Q$ is $\mathfrak{m}$-primary, then $I$ is polymatroidal.
4. **All-Dimension Sharpness Obstructions** (Theorem 1.4): $I_n$ ($n \ge 3$) shows that polymatroidality of all proper localizations plus linear syzygies through homological degree $n - 2$ is insufficient, and $L_n$ ($n \ge 4$) shows that linear quotients at $I$ and all $n$ one-variable deletions are insufficient.

## Five-Layer Verification Architecture

| Layer | File(s) | Scope |
|---|---|---|
| 1. Lean 4.36.0 (`Init`-only) | `lean/BandariHerzog.lean`, `lean/AuditAxioms.lean` | 19 universal all-$n$, all-$d$ combinatorial declarations (`warningAsError = true`; 0 `sorry`; 0 `Classical.choice`; axioms $\subseteq \{\text{propext}, \text{Quot.sound}\}$; `leanchecker --fresh` verified); outer induction over $n$, paragraph 1 of Lemma 4.4, and homological algebra are proved by hand in the manuscript |
| 2. Zero-Float Exact Python | `verify/verify_zero_float.py`, `certs/zero_float_certificate.json` | AST `(0,0,0,0)` (no floats, no `float()`, no float imports, no `/` true division) exact `int`/`Fraction`/$\mathbb{F}_p$ verification of Certificates C01-C11, including exact $\mathbb{Z}[t]$ Hilbert-Poincare polynomial identities |
| 3. 50-Digit Consistency Checks | `verify/hp_check.py` | `mpmath` 60-digit numerical consistency checks (`tol = 1e-50`, `HP_ALL_PASS`) of predicted Hilbert-Poincare numerators for $I_n$ ($n=3..8$) and $L_n$ ($n=4..8$) |
| 4. Adversarial Pytest Suite | `tests/test_bandari_herzog.py` | 13 tests under `pytest -v -W error` including adversarial single-deletion, Bandari-Herzog Example 2.10, prime-characteristic controls, and degree-slice saturation example |
| 5. Figures, TeX Parity & Integrity | `scripts/make_figures.py`, `scripts/check_tex_parity.py`, `SHA256SUMS` | Exact table/Lean/SHA-256 parity audit against `paper/main.tex`, zero en/em-dashes in TeX and PDF, LF-normalized `SHA256SUMS` |

## Reproduction

```bash
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh BandariHerzog && cd ..
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -v -W error tests/
python3 scripts/make_figures.py
python3 scripts/check_tex_parity.py
sha256sum --check SHA256SUMS
```
