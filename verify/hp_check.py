#!/usr/bin/env python3
"""
hp_check.py
50-digit mpmath numerical consistency checks for:
  "Complete Resolution of the Bandari-Herzog Conjecture on Monomial
   Localizations and Polymatroidal Ideals" (Lluis Eriksson)

Evaluates the predicted Hilbert-Poincare numerators of Family A (n = 3..8) and
Family B (n = 4..8) at rational test points to 50 decimal digits (working
precision 60 digits) and prints 50-digit generator density ratios.
Exact polynomial Hilbert-Poincare identities in Z[t] are verified independently
in verify_zero_float.py (Certificate C11).
"""

import mpmath as mp
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_zero_float as vzf

mp.mp.dps = 60


def hp_verify():
    tol = mp.mpf("1e-50")

    # 1. Exact Hilbert-Poincare Betti identity for Family A:
    #    For S/I_n: 0 -> K(-n) -> S/I_n -> S/m^n -> 0
    #    Hence sum_{i>=0, j} (-1)^i beta_{i,j}(I_n) t^j / (1-t)^n = Hilb(I_n, t)
    #    where Hilb(I_n, t) = Hilb(m^n, t) - t^n
    #    and Hilb(m^n, t) = 1/(1-t)^n - sum_{k=0}^{n-1} C(n+k-1, k) t^k.
    test_ts = [mp.mpf("1") / mp.mpf("3"), mp.mpf("1") / mp.mpf("5"), mp.mpf("2") / mp.mpf("7")]
    for n in range(3, 9):
        for t in test_ts:
            # Betti alternating sum numerator from exact closed formula of Theorem 4(a)
            num_betti = mp.mpf(0)
            for i in range(n):
                b_lin = mp.mpf(vzf.comb_int(n + i - 1, i) * vzf.comb_int(2 * n - 1, n + i) - vzf.comb_int(n, i))
                num_betti += ((-1) ** i) * b_lin * (t ** (n + i))
            # Unique nonlinear Betti number beta_{n-1, 2n}(I_n) = 1
            num_betti += ((-1) ** (n - 1)) * (t ** (2 * n))
            hilb_betti = num_betti / ((1 - t) ** n)

            # Direct Hilbert series of I_n = m^n \ {x_1...x_n}
            trunc = sum(mp.mpf(vzf.comb_int(n + k - 1, k)) * (t ** k) for k in range(n))
            hilb_direct = mp.mpf(1) / ((1 - t) ** n) - trunc - (t ** n)

            err = abs(hilb_betti - hilb_direct)
            assert err < tol, f"Family A Hilbert mismatch n={n}, t={t}: err={err}"

    # 2. Exact Hilbert-Poincare Betti identity for Family B (L_n, n = 4..8):
    #    Check sum_i (-1)^i beta_{i, 3+i}(L_n) t^{3+i} / (1-t)^n == Hilb(L_n, t)
    #    where Hilb(L_n, t) is computed directly from the 7-block decomposition!
    #    Let m = n - 3 = |Y|. A monomial u in S is in L_n iff:
    #      - deg_Y(u) >= 3; OR
    #      - deg_Y(u) == 2 and (u2 + u3 + u4 >= 1); OR
    #      - deg_Y(u) == 1 and u3 >= 1 and (u2 >= 1 or u4 >= 1); OR
    #      - deg_Y(u) == 0 and u2 >= 1 and u3 >= 1 and u4 >= 1.
    for n in range(4, 9):
        m = n - 3
        order = vzf.build_family_B_ordered(n)
        ok, counts = vzf.has_linear_quotients_in_order(order)
        assert ok
        for t in test_ts:
            num_betti = mp.mpf(0)
            for i in range(n):
                bi = sum(vzf.comb_int(c, i) for c in counts)
                num_betti += ((-1) ** i) * mp.mpf(bi) * (t ** (3 + i))
            hilb_betti = num_betti / ((1 - t) ** n)

            # Direct Hilbert series of L_n via disjoint deg_Y = 0, 1, 2, >=3 decomposition:
            # S_Y = 1/(1-t)^m; deg_Y = k has count C(m+k-1, k) * t^k.
            # On {x2, x3, x4}:
            #   deg_Y >= 3: [1/(1-t)^m - 1 - m*t - C(m+1,2)*t^2] * 1/(1-t)^3
            #   deg_Y == 2: C(m+1,2)*t^2 * [1/(1-t)^3 - 1]
            #   deg_Y == 1: m*t * [t/(1-t)] * [1/(1-t)^2 - 1]   (u3 >= 1 and (u2 >= 1 or u4 >= 1))
            #   deg_Y == 0: 1 * [t^3 / (1-t)^3]                 (u2, u3, u4 >= 1)
            q1 = mp.mpf(1) / ((1 - t) ** m)
            q3 = mp.mpf(1) / ((1 - t) ** 3)
            c2 = mp.mpf(vzf.comb_int(m + 1, 2))
            part_ge3 = (q1 - 1 - m * t - c2 * (t ** 2)) * q3
            part_eq2 = c2 * (t ** 2) * (q3 - 1)
            part_eq1 = m * t * (t / (1 - t)) * (mp.mpf(1) / ((1 - t) ** 2) - 1)
            part_eq0 = (t ** 3) * q3
            hilb_direct = part_ge3 + part_eq2 + part_eq1 + part_eq0

            err = abs(hilb_betti - hilb_direct)
            assert err < tol, f"Family B Hilbert mismatch n={n}, t={t}: err={err}"

    # 3. 50-digit exact ratios & generator density table for paper verification
    print("=== 50-DIGIT EXACT VERIFICATION SUMMARY ===")
    for n in [3, 4, 5, 6]:
        gA = vzf.comb_int(2 * n - 1, n) - 1
        totA = vzf.comb_int(2 * n - 1, n)
        ratioA = mp.mpf(gA) / mp.mpf(totA)
        print(f"I_{n}: |G|={gA}/{totA}, ratio={mp.nstr(ratioA, 50)}")
    for n in [4, 5, 6, 7, 8]:
        gB = vzf.family_B_generator_count_formula(n)
        totB = vzf.comb_int(n + 2, 3)
        ratioB = mp.mpf(gB) / mp.mpf(totB)
        print(f"L_{n}: |G|={gB}/{totB}, ratio={mp.nstr(ratioB, 50)}")

    print("HP_ALL_PASS")


if __name__ == "__main__":
    hp_verify()
