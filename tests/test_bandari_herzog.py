"""
test_bandari_herzog.py
Pytest suite (run with `pytest -W error`) with positive verifications and
adversarial negative controls for the Bandari-Herzog Conjecture resolution.
"""

import os
import sys
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))
import verify_zero_float as vzf


def test_ast_zero_float_strict():
    path = os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")
    assert vzf.audit_self_ast(path) == (0, 0, 0, 0)


def test_all_zero_float_certificates():
    res = vzf.run_all_certificates()
    assert res["AST_AUDIT"] == [0, 0, 0, 0]
    for key in [
        "C01_BH_Example_2_10",
        "C02_Family_A",
        "C03_C10_Family_B",
        "C04_Lemma1_Equivalence",
        "C05_C06_Polymatroid_Catalogue",
        "C07_Theorem2_Times_m_Power",
        "C08_Corollary3_Componentwise_Intersection",
        "C09_Characteristic_Independence",
        "C11_Exact_Hilbert_Polynomials",
    ]:
        assert res[key]["PASS"] is True


def test_adversarial_single_deletion_triggers_hollow_simplex():
    """
    Adversarial negative control: deleting any interior monomial from m^3 (n=3)
    or a Veronese-type polymatroid (n=4) without changing proper localizations
    breaks saturation and MUST produce beta_{n-1, >= d+n}(I) >= 1 over both Q and F_2.
    """
    # n=3, d=3: m^3 minus (1,1,1)
    G3 = vzf.build_family_A(3)
    assert not vzf.is_polymatroidal(G3)
    assert set(vzf.saturation_degree_d(G3)) != set(G3)
    tab3 = vzf.full_betti_table(G3, char=0)
    assert tab3.get((2, 6), 0) == 1
    assert vzf.full_betti_table(G3, char=2) == tab3

    # n=4, d=3: Veronese-type (2,2,2,2) minus (1,1,1,0) -- check if proper locs stay unchanged
    B = vzf.build_veronese_type(4, 3, [2, 2, 2, 2])
    B_hole = [u for u in B if u != (1, 1, 1, 0)]
    assert not vzf.is_polymatroidal(B_hole)
    # Since (1,1,1,0) lies in B = sat(B_hole), top syzygy beta_{3, >= 7} must be nonzero!
    assert (1, 1, 1, 0) in vzf.saturation_degree_d(B_hole)
    tab_hole = vzf.full_betti_table(B_hole, char=0)
    assert any(i == 3 and j >= 7 for (i, j) in tab_hole)


def test_adversarial_bh_example_2_10_all_three_parts():
    """Verify each of Bandari-Herzog Example 2.10 (a), (b), (c) fails the exact expected gate."""
    # (a) I and all I:x_i have linear resolution, yet I(p_{1,2}) has mixed degrees {1,2}
    ex_a = [(1, 0, 2), (2, 0, 1), (1, 1, 1), (0, 2, 1)]
    assert not vzf.is_polymatroidal(ex_a)
    assert vzf.has_linear_resolution_exact(ex_a, char=0)
    assert sorted({sum(u) for u in vzf.localize(ex_a, [0, 1])}) == [1, 2]

    # (b) I and all codim-1 locs have linear resolution, yet codim-2 loc has mixed degrees {1,2}
    ex_b = vzf.build_family_B_ordered(4)
    assert not vzf.is_polymatroidal(ex_b)
    assert vzf.has_linear_resolution_exact(ex_b, char=0)
    for k in range(4):
        assert vzf.has_linear_resolution_exact(vzf.localize_drop(ex_b, k), char=0)
    assert sorted({sum(u) for u in vzf.localize(ex_b, [0, 2])}) == [1, 2]

    # (c) All proper locs are (1) and relations are linear, yet beta_{2,6} = 1
    ex_c = vzf.build_family_A(3)
    assert not vzf.is_polymatroidal(ex_c)
    tab = vzf.full_betti_table(ex_c, char=0)
    assert all(j == 4 for (i, j) in tab if i == 1)
    assert tab.get((2, 6), 0) == 1


@pytest.mark.parametrize("n", [4, 5, 6, 7, 8])
def test_family_B_all_n_sharpness(n):
    order = vzf.build_family_B_ordered(n)
    assert len(order) == vzf.family_B_generator_count_formula(n)
    assert not vzf.is_polymatroidal(order)
    ok, counts = vzf.has_linear_quotients_in_order(order)
    assert ok and len(counts) == len(order)
    # Codimension-2 localization dropping x_2 (idx 1) and x_4 (idx 3) fails single-degree
    keep24 = [i for i in range(n) if i not in (1, 3)]
    loc24 = vzf.localize(order, keep24)
    assert sorted({sum(u) for u in loc24}) == [1, 2]


def test_adversarial_non_linear_order_rejected():
    """Adversarial check that has_linear_quotients_in_order rejects a non-LQ ordering."""
    # Putting x_2 x_3 x_4 first and x_1^3 second gives (x_2 x_3 x_4) : (x_1^3) = x_2 x_3 x_4 (deg 3 != 1)
    ord4 = vzf.build_family_B_ordered(4)
    bad = [ord4[-1], ord4[0]] + ord4[1:-1]
    ok, _ = vzf.has_linear_quotients_in_order(bad)
    assert ok is False


def test_theorem2_negative_control_unbounded_r():
    """
    Adversarial check for Theorem 2: I_3 * m^r = m^{3+r} is polymatroidal for r=1,2,3,
    yet I_3 is not polymatroidal because saturation fails at degree 3.
    """
    G3 = vzf.build_family_A(3)
    for r in (1, 2, 3):
        G3mr = vzf.multiply_by_m_power(G3, r)
        assert vzf.is_polymatroidal(G3mr)
        assert set(G3mr) == set(vzf.all_monomials(3, 3 + r))
    assert not vzf.is_polymatroidal(G3)


def test_characteristic_independence_all_primes():
    G4 = vzf.build_family_A(4)
    ref = vzf.full_betti_table(G4, char=0)
    for p in (2, 3, 5, 7):
        assert vzf.full_betti_table(G4, char=p) == ref


def test_degree_slice_saturation_strictly_weaker():
    r"""
    Verify that J = (x_i^2, x_i y_i : 1 <= i <= 3) in K[x_1,x_2,x_3,y_1,y_2,y_3]
    satisfies J_2 = (J^{sat})_2 while x_1 x_2 x_3 in (J^{sat})_3 \ J.
    """
    # Coordinates: (x1, x2, x3, y1, y2, y3)
    J = [
        (2, 0, 0, 0, 0, 0),
        (0, 2, 0, 0, 0, 0),
        (0, 0, 2, 0, 0, 0),
        (1, 0, 0, 1, 0, 0),
        (0, 1, 0, 0, 1, 0),
        (0, 0, 1, 0, 0, 1),
    ]
    assert set(vzf.saturation_degree_d(J)) == set(J)
    # x1 x2 x3 = (1, 1, 1, 0, 0, 0) is not in J, yet every variable multiple is in J
    w = (1, 1, 1, 0, 0, 0)
    assert not vzf.in_ideal(w, J)
    for k in range(6):
        wk = list(w)
        wk[k] += 1
        assert vzf.in_ideal(tuple(wk), J)
