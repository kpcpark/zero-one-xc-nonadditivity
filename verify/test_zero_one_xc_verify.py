"""
Deterministic pytest verification suite for ZeroOneXCNonadditivity:
`verify/zero_one_xc_verify.py` (`arXiv:2611.33631v2` Sec. 7.3 Q3 Part A 0/1 polytope
non-additivity & Part B zero-density beta-additivity).
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path

import pytest

import zero_one_xc_verify as zv


@pytest.fixture(scope="module")
def full_oracle_summary() -> dict:
    return zv.run_all_zero_one_xc_verifications(seed=zv.SEED)


def test_standalone_verify_bundle_files() -> None:
    verify_dir = Path(__file__).resolve().parent
    verify_path = verify_dir / "zero_one_xc_verify.py"
    req_path = verify_dir / "requirements.txt"
    runner_path = verify_dir / "run_verify.py"
    assert verify_path.exists()
    assert req_path.exists()
    assert runner_path.exists()
    verify_lines = verify_path.read_text(encoding="utf-8").splitlines()
    assert 1000 < len(verify_lines) < 5000


def test_top_level_zero_error_contract(full_oracle_summary: dict) -> None:
    assert full_oracle_summary["seed"] == zv.SEED
    assert full_oracle_summary["all_passed"] is True
    assert full_oracle_summary["exact_zero_error"] is True
    assert full_oracle_summary["max_abs_error"] == "0"


def test_section1_liu_graph_and_lemma7(full_oracle_summary: dict) -> None:
    s1 = full_oracle_summary["section_1_liu_lemma7"]
    assert s1["passed"] is True
    assert s1["max_abs_error"] == "0"
    assert s1["r_rank_qq"] == 11
    assert s1["r_kappa_zero"] is True
    assert s1["x_t_affine_exact"] is True
    assert s1["six_cycles_checked"] == 64
    assert s1["lemma7_39_cols_L_values"] == [2, 3, 8000, 10**6]
    assert s1["lemma7_1521_square_cols_checked"] == 1521
    assert s1["prop10_convex_pairs_checked"] == 30


def test_section2_tu_sign_flip_lifts_prop10_and_facets(full_oracle_summary: dict) -> None:
    s2 = full_oracle_summary["section_2_tu_q01_facets"]
    assert s2["passed"] is True
    assert s2["max_abs_error"] == "0"
    assert s2["tu_all_58_rows_valid"] is True
    assert s2["q01_2_eq_rank_qq"] == 12
    assert s2["q01_2_solves"] == 200
    assert s2["max_highs_dist"] < 1e-11
    assert s2["distinct_y_projections"] == s2["prop10_distinct_ys_checked"] >= 100
    assert s2["prop10_pairs_27gen_checked"] >= 625
    assert s2["s_col_lifts_verified"] == [2, 3, 8000, 20000, 10**6]
    assert s2["concrete_facets_witnessed"][2] == 440
    assert s2["concrete_facets_witnessed"][3] == 532
    assert s2["sampled_L8000_facets_checked"] == 24 + 44 + 48
    sym = s2["symbolic_all_L_ge_2"]
    assert sym["all_L_ge_2_facets_proved"] is True
    assert sym["edge_cases_proved"] == 24
    assert sym["z_cube_classes_proved"] == 22
    assert sym["w_cube_classes_proved"] == 24


def test_section3_sharpened_prop9_and_theorem_a3(full_oracle_summary: dict) -> None:
    s3 = full_oracle_summary["section_3_prop9_a3"]
    assert s3["passed"] is True
    assert s3["max_abs_error"] == "0"
    assert s3["x0_all_64_cycles_pos2_neg1"] is True
    assert s3["sympy_monotone_lt_1_all_L_ge_8000"] is True

    by_lt = {(row["L"], row["tau"]): row for row in s3["exact_table"]}
    r8000 = by_lt[(8000, "1/210")]
    assert r8000["inv_L_tau"] == "21/800"
    assert Fraction(r8000["inv_L_tau"]) <= Fraction(1, 38)
    assert r8000["c2"] == "365621/1596000"
    assert Fraction(r8000["c3_split"]) < Fraction(r8000["c3_cons"])
    assert r8000["c3_cons"] == "194943333411/208088000000"
    assert Fraction(r8000["c3_cons"]) < 1

    for L_val, tau_str in [(20000, "1/300"), (10**6, "1/5000"), (20000, "1/210"), (10**6, "1/210")]:
        row = by_lt[(L_val, tau_str)]
        assert Fraction(row["c2"]) < 1
        assert Fraction(row["c3_split"]) < Fraction(row["c3_cons"]) < 1

    assert s3["theorem_a3_L8000"] == {
        "L": 8000,
        "D0": 368116,
        "dim": 1104336,
        "facets": 1472488,
        "xc": 1472478,
        "xc_sq": 2944955,
        "delta": 1,
    }
    assert len(s3["rd_checks"]) == 5
    for rd in s3["rd_checks"]:
        assert 2 * rd["xc"] - rd["xc_sq"] == 1
        assert rd["dim"] == 1104336 + rd["d"]
        assert rd["facets"] == 1472488 + 2 * rd["d"]


def test_section4_2d_q01_20d_wedge_and_property_star_ladder(full_oracle_summary: dict) -> None:
    s4 = full_oracle_summary["section_4_2d_20d_ladder"]
    assert s4["passed"] is True
    assert s4["max_abs_error"] == "0"
    assert s4["D0"] == 7
    assert s4["exact_vertices_7d"] == 21
    assert s4["dim_6d_full"] == 6
    assert s4["base_14_facets_irredundant"] is True
    assert s4["highs_50_7d_max_dist"] < 1e-11
    assert s4["wedged_20d_vertices"] == 2688
    assert s4["dim_20d"] == 20
    assert s4["highs_50_20d_max_dist"] < 1e-11
    assert s4["facets_28_irredundant_rank19"] is True
    assert s4["ladder_14step_property_star_pairs"] == 182
    assert s4["ladder_28step_square_property_star_pairs"] == 756


def test_section5_part_b_beta_primal_dual_and_boundaries(full_oracle_summary: dict) -> None:
    s5 = full_oracle_summary["section_5_part_b_beta"]
    assert s5["passed"] is True
    assert s5["max_abs_error"] == "0"
    assert s5["catch5_hexagon_antipodal_fails"] is True
    assert s5["fix3_bipyr_delta2_gt_half"] is True
    assert s5["Delta52_sq_bounds"] == {"xc": 9, "beta": "2/5", "xc_sq_lb": 15, "delta_ub": 3}

    expected_betas = {
        "S_L2": ("24x39", "1/3"),
        "P_L2": ("50x150", "1/3"),
        "cube_3": ("6x8", "1/2"),
        "diamond_3": ("8x6", "1/2"),
        "Delta_4_2": ("8x6", "1/2"),
        "Delta_6_3": ("12x20", "1/2"),
        "hexagon": ("6x6", "1/3"),
        "bipyr_Delta_2": ("6x5", "2/3"),
        "bipyramid_5": ("10x7", "1/2"),
        "bipyramid_6": ("12x8", "1/2"),
        "Delta_5_2": ("10x10", "2/5"),
        "W_2_N1": ("10x78", "1/2"),
        "W_2_N2": ("56x150", "1/2"),
        "W_2_sq_N1": ("20x6084", "1/2"),
        "W_2_sq_N2": ("112x22500", "1/2"),
        "W_2_N6_liu_witness": ("1080x438", "1/2"),
        "W_3_N1": ("8x52", "1/4"),
        "Delta52_o1_Delta42": ("18x60", "2/5"),
        "S_o1_Delta42": ("32x234", "1/3"),
        "W2_o1_W3_N1": ("18x4056", "1/4"),
    }
    cases = s5["cases"]
    for name, (exp_shape, exp_beta) in expected_betas.items():
        row = cases[name]
        assert row["shape"] == exp_shape
        assert row["beta"] == exp_beta
        assert row["lb"] == row["ub"] == exp_beta


def test_direct_prop10_and_lemma7_spot_unit() -> None:
    G = zv.build_liu_graph()
    S, meta = zv.build_liu_s_matrix(G, 8000)
    assert S.shape == (24, 39)
    for ci, (t, u) in enumerate(meta):
        w = zv._lemma7_14_weights(t, u, 8000)
        assert all(val >= 0 for val in w)
    y_test = [Fraction(0) if i == G["v0"] else Fraction(3, 2) for i in range(12)]
    dec = zv.prop10_decompose_y(G, y_test)
    assert dec["a_lo"] <= dec["a_hi"]
    assert sum(dec["alphas"]) == 1
    assert all(ui >= 0 for ui in dec["u"])
