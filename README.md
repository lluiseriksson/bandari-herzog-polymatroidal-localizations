# Complete Resolution of the Bandari-Herzog Conjecture on Monomial Localizations and Polymatroidal Ideals

**Author:** Lluis Eriksson (`editor@airr.science`)  
**License:** MIT  

## Overview

This repository accompanies the manuscript *Complete Resolution of the Bandari-Herzog Conjecture on Monomial Localizations and Polymatroidal Ideals* (`paper/main.tex`, `paper/main.pdf`), which proves unconditionally for all numbers of variables $n \ge 1$, all generator degrees $d \ge 0$, and every field $K$ regardless of characteristic:

1. **Bandari-Herzog Conjecture (Eur. J. Combin. 34, 2013, Conjecture 2.9)** and its strictly sharper top-syzygy characterization (Theorem 1.1): a nonzero monomial ideal $I \subset K[x_1,\dots,x_n]$ is polymatroidal if and only if for every nonempty monomial prime ideal $P = \mathfrak{p}_A$, the monomial localization $I(P)$ is generated in a single degree $d_P$ and satisfies $\beta_{|A|-1, j}^{S_A}(I(P)) = 0$ for all $j \ge d_P + |A|$ (equivalently, $I(P) = I(P)^{\mathrm{sat}}_{\ge d_P}$).
2. **Bandari-Herzog Statement `(*)` & Bandari (J. Algebraic Syst. 2024)** (Theorem 1.2): if $I$ is generated in degree $d$ with $I = I^{\mathrm{sat}}_{\ge d}$ and $I\mathfrak{m}^r$ is polymatroidal for some $r \ge 1$, then $I$ is polymatroidal.
3. **Componentwise-Polymatroidal Primary Intersection** (Corollary 1.3): if $I = J \cap Q$ is generated in degree $d$ with $I = I^{\mathrm{sat}}_{\ge d}$, $J$ is componentwise polymatroidal, and $Q$ is $\mathfrak{m}$-primary, then $I$ is polymatroidal.
4. **All-Dimension Sharpness Families** (Theorem 1.4): $I_n$ ($n \ge 3$) proves minimality of the top homological degree $n - 1$, and $L_n$ ($n \ge 4$) proves necessity of codimension-2 localizations.

## Five-Layer Verification Architecture

| Layer | File(s) | Scope |
|---|---|---|
| 1. Lean 4.36.0 (`Init`-only) | `lean/BandariHerzog.lean`, `lean/AuditAxioms.lean` | 19 universal all-$n$, all-$d$ theorems; `warningAsError = true`; 0 `sorry`; 0 `Classical.choice`; axioms $\subseteq \{\text{propext}, \text{Quot.sound}\}$; `leanchecker --fresh` verified |
| 2. Zero-Float Exact Python | `verify/verify_zero_float.py`, `certs/zero_float_certificate.json` | AST `(0,0,0)` exact `int`/`Fraction`/$\mathbb{F}_p$ verification of certificates C01-C10 |
| 3. 50-Digit High Precision | `verify/hp_check.py` | `mpmath` 60-digit verification (`tol = 1e-50`, `HP_ALL_PASS`) of Hilbert-Poincare identities for $I_n$ ($n=3..8$) and $L_n$ ($n=4..8$) |
| 4. Adversarial Pytest Suite | `tests/test_bandari_herzog.py` | 12 tests under `pytest -v -W error` including adversarial single-deletion, Bandari-Herzog Example 2.10, and prime-characteristic controls |
| 5. Figures, TeX Parity & Integrity | `scripts/make_figures.py`, `scripts/check_tex_parity.py`, `SHA256SUMS` | Exact table/Lean parity audit against `paper/main.tex`, zero en/em-dashes in TeX and PDF, LF-normalized `SHA256SUMS` |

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
