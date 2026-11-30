import ZeroOneXCNonadditivity.ProductNonnegRank
import ZeroOneXCNonadditivity.BetaAdditivity
import ZeroOneXCNonadditivity.TUZeroOneTransfer
import ZeroOneXCNonadditivity.BTULiuGraph
import ZeroOneXCNonadditivity.BTULiuBounds
import ZeroOneXCNonadditivity.ZeroOneSubadditivity

/-!
# ZeroOneXCNonadditivity

Barrel entry module exporting the full Lean 4.36.0 formalization of:
1. **Part A (`arXiv:2611.33631v2`, §7.3 Question 3, Part A):** Complete structural
   resolution of non-additivity of extension complexity for full-dimensional `0/1`
   polytopes under Cartesian products (`P_{01}(L)` for all `L ≥ 8000`, concrete
   `L = 8000` in `ℝ^{1,104,336}`, lifting to every ambient dimension `N ≥ 1,104,336`,
   and iterated powers `P_{01}(L)^n`).
2. **Part B (`arXiv:2611.33631v2`, §7.3 Question 3, Part B):** General zero-density
   `β`-additivity theorem (`β(A) + β(B) ≥ 1 ⇒ rk_+(A ⊗_1 B) = rk_+(A) + rk_+(B)`),
   the dual free-sum theorem (`xc(Q₁ ⊕ Q₂) = xc(Q₁) + xc(Q₂)`), parameterized
   subadditivity lower bounds for `β(A) + β(B) ≤ 1`, and structural geometric
   classifications (cubes, cross-polytopes, balanced hypersimplices, antipodally
   covered polytopes, bipyramids, regular hexagon counterexample, and Liu's
   `M_{(2,n)}` / wedged `U_n` family).
-/

namespace ZeroOneXCNonadditivity

open Phase6Mathlib.ZeroOneXC

/-- Top-level conjunction uniting all principal Part A and Part B theorems in
    standalone `ZeroOneXCNonadditivity`. -/
theorem main_zero_one_xc_summary :
    -- Part A: Full-dimensional 0/1 non-additivity for all L ≥ 8000, all N ≥ 1,104,336, and all powers
    (∀ (L : ℕ), 8000 ≤ L →
      (∀ v j, (P01Polytope L).vert v j = 0 ∨ (P01Polytope L).vert v j = 1) ∧
      Module.finrank ℝ (vectorSpan ℝ (P01Polytope L).polySet) = 138 * L + 336 ∧
      (∀ i, HasSingleTightWitness (P01Polytope L) i) ∧
      xc (P01Polytope L) = 184 * L + 478 ∧
      xc ((P01Polytope L).prod (P01Polytope L)) = 368 * L + 955 ∧
      xc ((P01Polytope L).prod (P01Polytope L)) = 2 * xc (P01Polytope L) - 1 ∧
      xc ((P01Polytope L).prod (P01Polytope L)) < 2 * xc (P01Polytope L)) ∧
    (∀ (N : ℕ), 1104336 ≤ N →
      ∃ (I V : ℕ) (P : PolytopeRep N I V),
        (∀ v j, P.vert v j = 0 ∨ P.vert v j = 1) ∧
        Module.finrank ℝ (vectorSpan ℝ P.polySet) = N ∧
        (∀ i, HasSingleTightWitness P i) ∧
        I = 1472488 + 2 * (N - 1104336) ∧
        xc P = 1472478 + 2 * (N - 1104336) ∧
        xc (P.prod P) = 2 * xc P - 1 ∧
        xc (P.prod P) < 2 * xc P) ∧
    (∀ (L : ℕ), 8000 ≤ L →
      (∀ (n : ℕ), 2 ≤ n →
        xc (polyPowSucc (P01Polytope L) (n - 1)) ≤ n * xc (P01Polytope L) - n / 2) ∧
      (∀ (m : ℕ), 1 ≤ m →
        (xc (polyPowSucc (P01Polytope L) (2 * m - 1)) : ℝ) / ((2 * m : ℝ) * (xc (P01Polytope L) : ℝ)) ≤
          1 - 1 / (2 * (xc (P01Polytope L) : ℝ)) ∧
        1 - 1 / (2 * (xc (P01Polytope L) : ℝ)) < 1)) ∧
    -- Part B: Concrete zero-density boundaries & Liu M_{(2,n)} / U_n self-additivity
    (zeroDensity regHexSlack = 1 / 3 ∧ zeroDensity regHexSlack < 1 / 2) ∧
    (zeroDensity triBipyrSlack = 2 / 3 ∧ (1 : ℝ) / 2 < zeroDensity triBipyrSlack) ∧
    (∀ (n N : ℕ), 1 ≤ N → ∀ (Λ : ℝ), 0 ≤ Λ →
      nonnegRank (oneProduct (iterOneProduct (liuW2Matrix N Λ) n)
                             (iterOneProduct (liuW2Matrix N Λ) n)) =
      2 * nonnegRank (iterOneProduct (liuW2Matrix N Λ) n)) ∧
    (∀ (n N k : ℕ), 1 ≤ N → ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ (σ : Fin k → IterCol (LiuW2Col N) n → ℝ),
      (∀ t c, 0 ≤ σ t c) → (∀ t, ∃ c, 0 < σ t c) →
      (∀ r, ∃ c, iterOneProduct (liuW2Matrix N Λ) n r c = 0) →
      (∀ t r, ∃ c, iterOneProduct (liuW2Matrix N Λ) n r c = 0 ∧ 0 < σ t c) →
      nonnegRank (oneProduct (iterWedgeMatrix (iterOneProduct (liuW2Matrix N Λ) n) σ)
                             (iterWedgeMatrix (iterOneProduct (liuW2Matrix N Λ) n) σ)) =
      2 * nonnegRank (iterWedgeMatrix (iterOneProduct (liuW2Matrix N Λ) n) σ)) := by
  refine ⟨theorem_A3_zero_one_nonadditive, corollary_A3_every_dimension, ?_,
    regular_hexagon_zeroDensity_eq_third, triangular_bipyramid_zeroDensity_eq_two_thirds,
    liu_M2n_self_additive, liu_Un_wedged_self_additive⟩
  intro L hL
  have h := corollary_A3_powers_and_asymptotic L hL
  refine ⟨fun n hn => (h.1 n hn).2.2.2, fun m hm => ?_⟩
  have hm' := h.2 m hm
  exact ⟨hm'.2.1, hm'.2.2⟩

end ZeroOneXCNonadditivity
