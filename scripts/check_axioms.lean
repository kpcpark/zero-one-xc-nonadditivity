import ZeroOneXCNonadditivity

/-!
Axiom audit script for `ZeroOneXCNonadditivity`.
Verifies that every principal theorem in Part A and Part B depends only on the
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
-/

#print axioms Phase6Mathlib.ZeroOneXC.theorem_A1_cubeWedged_xc
#print axioms Phase6Mathlib.ZeroOneXC.theorem_A1_cubeWedged_xc_sq
#print axioms Phase6Mathlib.ZeroOneXC.prop9_liuSBlock_lb
#print axioms Phase6Mathlib.ZeroOneXC.theorem_A2_liu_M01_exact_ranks
#print axioms Phase6Mathlib.ZeroOneXC.P01Polytope_facets_irredundant
#print axioms Phase6Mathlib.ZeroOneXC.theorem_A3_zero_one_nonadditive
#print axioms Phase6Mathlib.ZeroOneXC.theorem_A3_concrete_L8000
#print axioms Phase6Mathlib.ZeroOneXC.corollary_A3_every_dimension
#print axioms Phase6Mathlib.ZeroOneXC.corollary_A3_powers_and_asymptotic
#print axioms Phase6Mathlib.ZeroOneXC.theorem_B1a_beta_additivity
#print axioms Phase6Mathlib.ZeroOneXC.corollary_B1a_polytope_additivity
#print axioms Phase6Mathlib.ZeroOneXC.theorem_B1b_parameterized_lb
#print axioms Phase6Mathlib.ZeroOneXC.zeroDensity_oneProduct_eq_min
#print axioms Phase6Mathlib.ZeroOneXC.antipodalFacetCovered_zeroDensity_ge_half
#print axioms Phase6Mathlib.ZeroOneXC.cube_zeroDensity_eq_half
#print axioms Phase6Mathlib.ZeroOneXC.crossPolytope_zeroDensity_eq_half
#print axioms Phase6Mathlib.ZeroOneXC.hypersimplex_zeroDensity_eq
#print axioms Phase6Mathlib.ZeroOneXC.balanced_hypersimplex_zeroDensity_eq_half
#print axioms Phase6Mathlib.ZeroOneXC.hypersimplex_5_2_bounds
#print axioms Phase6Mathlib.ZeroOneXC.regular_hexagon_zeroDensity_eq_third
#print axioms Phase6Mathlib.ZeroOneXC.bipyramid_zeroDensity_ge_half
#print axioms Phase6Mathlib.ZeroOneXC.triangular_bipyramid_zeroDensity_eq_two_thirds
#print axioms Phase6Mathlib.ZeroOneXC.dual_free_sum_additivity
#print axioms Phase6Mathlib.ZeroOneXC.liuW2_zeroDensity_eq_half
#print axioms Phase6Mathlib.ZeroOneXC.liu_M2n_self_additive
#print axioms Phase6Mathlib.ZeroOneXC.liu_Un_wedged_self_additive
#print axioms ZeroOneXCNonadditivity.main_zero_one_xc_summary
