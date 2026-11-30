import ZeroOneXCNonadditivity.BTULiuBounds
import ZeroOneXCNonadditivity.BetaAdditivity

/-!
# Phase 6 Sprint 10 (Module 6): Theorem A3 — Full-Dimensional `0/1` Polytopes Violating Product Additivity

## [PRIMARY_SOURCE_ANCHOR]
- **`arXiv:2611.33631v2` (Minhao Liu, 2026-11-27, *Unbounded savings in the extension complexity
  of Cartesian products*):**
  - Resolves Section 7.3 Question 3 Part A in the negative across every dimension `N ≥ 1,104,336`
    (explicit parameter `L ≥ 8000`, concrete base `L = 8000` in `ℝ^{1,104,336}` with `1,472,488`
    irredundant facets, `xc = 1,472,478`, `xc(P × P) = 2,944,955 = 2 xc(P) - 1`) and yields
    unbounded additive savings `(2m) xc(P) - xc(P^{2m}) ≥ m` with asymptotic power ratio `< 1`.

## Module 6 Scope (`Phase6Mathlib.ZeroOneXC`)
1. Geometric `cast`, `prod`, and `unitCubeProd` transport for `HasStrictInterior` and
   `HasSingleTightWitness`.
2. Full-dimensional `0/1` family `P01Polytope (L : ℕ)` in `ℝ^{138 L + 336}` with `184 L + 488`
   facets, Theorem A3 (`L ≥ 8000`), and concrete `L = 8000` instantiation.
3. All-dimension `[0, 1]`-lifting corollary (`∀ N ≥ 1,104,336`) and recursive Cartesian-power
   unbounded-savings / sub-1 asymptotic ratio corollary.
-/

namespace Phase6Mathlib.ZeroOneXC

open Finset Matrix

section CastAndProdGeometry

private lemma verts01_cast {d d' I I' V V' : ℕ} (hd : d = d') (hI : I = I') (hV : V = V')
    (P : PolytopeRep d I V) (h01 : ∀ v j, P.vert v j = 0 ∨ P.vert v j = 1) :
    ∀ v j, (P.cast hd hI hV).vert v j = 0 ∨ (P.cast hd hI hV).vert v j = 1 := by
  subst hd; subst hI; subst hV; exact h01

private lemma tight_cast {d d' I I' V V' : ℕ} (hd : d = d') (hI : I = I') (hV : V = V')
    (P : PolytopeRep d I V) (ht : ∀ i, ∃ v, slackMatrix P i v = 0) :
    ∀ i, ∃ v, slackMatrix (P.cast hd hI hV) i v = 0 := by
  subst hd; subst hI; subst hV; exact ht

private lemma hasStrictInterior_cast {d d' I I' V V' : ℕ}
    (hd : d = d') (hI : I = I') (hV : V = V')
    (P : PolytopeRep d I V) (hInt : HasStrictInterior P) :
    HasStrictInterior (P.cast hd hI hV) := by
  subst hd; subst hI; subst hV; exact hInt

private lemma hasSingleTightWitness_cast {d d' I I' V V' : ℕ}
    (hd : d = d') (hI : I = I') (hV : V = V')
    (P : PolytopeRep d I V) (hW : ∀ i, HasSingleTightWitness P i) :
    ∀ i, HasSingleTightWitness (P.cast hd hI hV) i := by
  subst hd; subst hI; subst hV; exact hW

private lemma xc_prod_cast_self {d d' I I' V V' : ℕ}
    (hd : d = d') (hI : I = I') (hV : V = V') (P : PolytopeRep d I V) :
    xc ((P.cast hd hI hV).prod (P.cast hd hI hV)) = xc (P.prod P) := by
  subst hd; subst hI; subst hV; rfl

private lemma tight_of_singleTight {d I V : ℕ} (P : PolytopeRep d I V)
    (hW : ∀ i, HasSingleTightWitness P i) :
    ∀ i : Fin I, ∃ v : Fin V, slackMatrix P i v = 0 := fun i => by
  obtain ⟨u₁, hu₁_mem, htight, _⟩ := hW i
  obtain ⟨lam, hlam0, hlam1, hlamu⟩ := (P.mem_polySet_iff_weights u₁).mp hu₁_mem
  have hdot : (∑ v : Fin V, lam v * ∑ j : Fin d, P.A i j * P.vert v j) =
      ∑ j : Fin d, P.A i j * u₁ j := by
    calc (∑ v : Fin V, lam v * ∑ j : Fin d, P.A i j * P.vert v j)
        = ∑ v : Fin V, ∑ j : Fin d, P.A i j * (lam v * P.vert v j) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin d, P.A i j * ∑ v : Fin V, lam v * P.vert v j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Fin d, P.A i j * u₁ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hlamu j]
  have hsum0 : ∑ v : Fin V, lam v * slackMatrix P i v = 0 := by
    simp_rw [slackMatrix, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam1, one_mul, hdot]
    exact htight
  have hpos : ∃ v : Fin V, 0 < lam v := by
    by_contra hnone
    push Not at hnone
    have hle0 : ∑ v : Fin V, lam v ≤ 0 := Finset.sum_nonpos fun v _ => hnone v
    linarith
  obtain ⟨v, hv⟩ := hpos
  have hterm0 : lam v * slackMatrix P i v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
      mul_nonneg (hlam0 w) (slackMatrix_nonneg P i w)).mp hsum0 v (Finset.mem_univ v)
  exact ⟨v, (mul_eq_zero.mp hterm0).resolve_left hv.ne'⟩

private def prodVec {d₁ d₂ : ℕ} (u : Fin d₁ → ℝ) (w : Fin d₂ → ℝ) : Fin (d₁ + d₂) → ℝ :=
  fun j => (finSumFinEquiv.symm j).elim u w

private lemma prod_eval_row {d₁ I₁ V₁ d₂ I₂ V₂ : ℕ}
    (P : PolytopeRep d₁ I₁ V₁) (Q : PolytopeRep d₂ I₂ V₂)
    (u : Fin d₁ → ℝ) (w : Fin d₂ → ℝ) (i : Fin (I₁ + I₂)) :
    (∑ j : Fin (d₁ + d₂), (P.prod Q).A i j * prodVec u w j) =
      (finSumFinEquiv.symm i).elim
        (fun i₁ => ∑ j₁ : Fin d₁, P.A i₁ j₁ * u j₁)
        (fun i₂ => ∑ j₂ : Fin d₂, Q.A i₂ j₂ * w j₂) := by
  dsimp only [PolytopeRep.prod, prodVec]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  cases finSumFinEquiv.symm i with
  | inl i₁ => simp [Sum.elim_inl]
  | inr i₂ => simp [Sum.elim_inr]

private lemma prodVec_mem_polySet {d₁ I₁ V₁ d₂ I₂ V₂ : ℕ}
    (P : PolytopeRep d₁ I₁ V₁) (Q : PolytopeRep d₂ I₂ V₂)
    {u : Fin d₁ → ℝ} {w : Fin d₂ → ℝ} (hu : u ∈ P.polySet) (hw : w ∈ Q.polySet) :
    prodVec u w ∈ (P.prod Q).polySet := fun i => by
  rw [prod_eval_row]
  dsimp only [PolytopeRep.prod]
  cases finSumFinEquiv.symm i with
  | inl i₁ => exact hu i₁
  | inr i₂ => exact hw i₂

private lemma hasStrictInterior_prod {d₁ I₁ V₁ d₂ I₂ V₂ : ℕ}
    (P : PolytopeRep d₁ I₁ V₁) (Q : PolytopeRep d₂ I₂ V₂)
    (hIntP : HasStrictInterior P) (hIntQ : HasStrictInterior Q) :
    HasStrictInterior (P.prod Q) := by
  obtain ⟨u₀, hu₀⟩ := hIntP
  obtain ⟨w₀, hw₀⟩ := hIntQ
  refine ⟨prodVec u₀ w₀, fun i => ?_⟩
  rw [prod_eval_row]
  dsimp only [PolytopeRep.prod]
  cases finSumFinEquiv.symm i with
  | inl i₁ => exact hu₀ i₁
  | inr i₂ => exact hw₀ i₂

private lemma hasSingleTightWitness_prod {d₁ I₁ V₁ d₂ I₂ V₂ : ℕ}
    (P : PolytopeRep d₁ I₁ V₁) (Q : PolytopeRep d₂ I₂ V₂)
    (hIntP : HasStrictInterior P) (hIntQ : HasStrictInterior Q)
    (hWP : ∀ i₁, HasSingleTightWitness P i₁)
    (hWQ : ∀ i₂, HasSingleTightWitness Q i₂) :
    ∀ i : Fin (I₁ + I₂), HasSingleTightWitness (P.prod Q) i := fun i => by
  obtain ⟨u₀, hu₀⟩ := hIntP
  obtain ⟨w₀, hw₀⟩ := hIntQ
  have hu₀_mem : u₀ ∈ P.polySet := fun i₁ => (hu₀ i₁).le
  have hw₀_mem : w₀ ∈ Q.polySet := fun i₂ => (hw₀ i₂).le
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂
  · obtain ⟨u₁, hu₁_mem, htight, hother⟩ := hWP i₁
    refine ⟨prodVec u₁ w₀, prodVec_mem_polySet P Q hu₁_mem hw₀_mem, ?_, ?_⟩
    · rw [prod_eval_row]
      dsimp only [PolytopeRep.prod]
      rw [hi]
      exact htight
    · intro i' hne'
      rw [prod_eval_row]
      dsimp only [PolytopeRep.prod]
      rcases hi' : finSumFinEquiv.symm i' with i₁' | i₂'
      · have hne1 : i₁' ≠ i₁ := fun heq => hne' (finSumFinEquiv.symm.injective (by rw [hi', hi, heq]))
        exact hother i₁' hne1
      · exact sub_pos.mpr (hw₀ i₂')
  · obtain ⟨w₁, hw₁_mem, htight, hother⟩ := hWQ i₂
    refine ⟨prodVec u₀ w₁, prodVec_mem_polySet P Q hu₀_mem hw₁_mem, ?_, ?_⟩
    · rw [prod_eval_row]
      dsimp only [PolytopeRep.prod]
      rw [hi]
      exact htight
    · intro i' hne'
      rw [prod_eval_row]
      dsimp only [PolytopeRep.prod]
      rcases hi' : finSumFinEquiv.symm i' with i₁' | i₂'
      · exact sub_pos.mpr (hu₀ i₁')
      · have hne2 : i₂' ≠ i₂ := fun heq => hne' (finSumFinEquiv.symm.injective (by rw [hi', hi, heq]))
        exact hother i₂' hne2

private lemma hasStrictInterior_unitInterval : HasStrictInterior unitIntervalRep := by
  refine ⟨fun _ => (1 / 2 : ℝ), fun i => ?_⟩
  fin_cases i <;> norm_num [unitIntervalRep]

private lemma hasSingleTightWitness_unitInterval :
    ∀ i : Fin 2, HasSingleTightWitness unitIntervalRep i := fun i => by
  fin_cases i
  · refine ⟨fun _ => 0, fun j => by fin_cases j <;> simp [unitIntervalRep],
      by simp [unitIntervalRep], fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · norm_num [unitIntervalRep]
  · refine ⟨fun _ => 1, fun j => by fin_cases j <;> simp [unitIntervalRep],
      by simp [unitIntervalRep], fun j hj => ?_⟩
    fin_cases j
    · norm_num [unitIntervalRep]
    · exact absurd rfl hj

private lemma hasStrictInterior_unitCubeProd {d I V : ℕ} (P : PolytopeRep d I V) (k : ℕ)
    (hInt : HasStrictInterior P) :
    HasStrictInterior (unitCubeProd P k) := by
  induction k with
  | zero => exact hasStrictInterior_cast (by omega) (by omega) (by omega) P hInt
  | succ k ih =>
    exact hasStrictInterior_cast (by omega) (by omega) (by rw [Nat.pow_succ, ← Nat.mul_assoc])
      ((unitCubeProd P k).prod unitIntervalRep)
      (hasStrictInterior_prod _ _ ih hasStrictInterior_unitInterval)

private lemma hasSingleTightWitness_unitCubeProd {d I V : ℕ} (P : PolytopeRep d I V) (k : ℕ)
    (hInt : HasStrictInterior P) (hW : ∀ i, HasSingleTightWitness P i) :
    ∀ i, HasSingleTightWitness (unitCubeProd P k) i := by
  induction k with
  | zero => exact hasSingleTightWitness_cast (by omega) (by omega) (by omega) P hW
  | succ k ih =>
    exact hasSingleTightWitness_cast (by omega) (by omega) (by rw [Nat.pow_succ, ← Nat.mul_assoc])
      ((unitCubeProd P k).prod unitIntervalRep)
      (hasSingleTightWitness_prod _ _ (hasStrictInterior_unitCubeProd P k hInt)
        hasStrictInterior_unitInterval ih hasSingleTightWitness_unitInterval)

end CastAndProdGeometry

section TheoremA3AndCorollaries

/-- Vertex count of `P_{01}(L)` as a cube-wedged lift of `Q_{01}^{full}(L)`. -/
noncomputable def P01Verts (L : ℕ) : ℕ :=
  Fintype.card (Fin (Fintype.card (liuBipartiteSpec L).BinCode) ×
    (Fin (2 * (liuBipartiteSpec L).D0) → Bool))

private lemma P01Verts_eq (L : ℕ) :
    Fintype.card (Fin (Fintype.card (liuBipartiteSpec L).BinCode) ×
      (Fin (2 * (liuBipartiteSpec L).D0) → Bool)) = P01Verts L := rfl

private lemma P01_dim_eq (L : ℕ) :
    (liuBipartiteSpec L).Dfull + 2 * (liuBipartiteSpec L).D0 = 138 * L + 336 := by
  rw [liuSpec_Dfull, liuSpec_D0]; ring

private lemma P01_facets_eq (L : ℕ) :
    (liuBipartiteSpec L).I + 2 * (2 * (liuBipartiteSpec L).D0) = 184 * L + 488 := by
  have hI : (liuBipartiteSpec L).I = 24 := rfl
  rw [hI, liuSpec_D0]; ring

/-- Explicit `0/1` polytope family `P_{01}(L) ⊆ ℝ^{138 L + 336}` with `184 L + 488` facets. -/
noncomputable def P01Polytope (L : ℕ) :
    PolytopeRep (138 * L + 336) (184 * L + 488) (P01Verts L) :=
  ((liuBipartiteSpec L).cubeWedgedFull (liu_binVerts_nonempty L)).cast
    (P01_dim_eq L) (P01_facets_eq L) (P01Verts_eq L)

theorem P01Polytope_verts_01 :
    ∀ (L : ℕ) (v : Fin (P01Verts L)) (j : Fin (138 * L + 336)),
      (P01Polytope L).vert v j = 0 ∨ (P01Polytope L).vert v j = 1 := fun L =>
  verts01_cast (P01_dim_eq L) (P01_facets_eq L) (P01Verts_eq L)
    ((liuBipartiteSpec L).cubeWedgedFull (liu_binVerts_nonempty L))
    ((liuBipartiteSpec L).cubeWedgedFull_verts_01 (liu_binVerts_nonempty L))

theorem P01Polytope_strict_interior :
    ∀ (L : ℕ), HasStrictInterior (P01Polytope L) := fun L =>
  hasStrictInterior_cast (P01_dim_eq L) (P01_facets_eq L) (P01Verts_eq L)
    ((liuBipartiteSpec L).cubeWedgedFull (liu_binVerts_nonempty L))
    (cubeWedgedPolytope_strict_interior _ (liuFullDim_strict_interior L))

theorem P01Polytope_all_single_tight :
    ∀ (L : ℕ), 2 ≤ L → ∀ i : Fin (184 * L + 488), HasSingleTightWitness (P01Polytope L) i :=
  fun L hL =>
    hasSingleTightWitness_cast (P01_dim_eq L) (P01_facets_eq L) (P01Verts_eq L)
      ((liuBipartiteSpec L).cubeWedgedFull (liu_binVerts_nonempty L))
      (cubeWedgedPolytope_all_single_tight _ (liuFullDim_strict_interior L)
        (fun r => liuFullDim_edge_single_tight L hL r))

/-- All `184 L + 488` defining inequalities of `P_{01}(L)` are mutually distinct and irredundant. -/
theorem P01Polytope_facets_irredundant :
    ∀ (L : ℕ), 2 ≤ L → ∀ i : Fin (184 * L + 488),
      (∃ u_out : Fin (138 * L + 336) → ℝ,
        (∀ i' ≠ i, ∑ j, (P01Polytope L).A i' j * u_out j ≤ (P01Polytope L).b i') ∧
        (P01Polytope L).b i < ∑ j, (P01Polytope L).A i j * u_out j) ∧
      (∀ i' ≠ i, {u ∈ (P01Polytope L).polySet | ∑ j, (P01Polytope L).A i j * u j = (P01Polytope L).b i} ≠
        {u ∈ (P01Polytope L).polySet | ∑ j, (P01Polytope L).A i' j * u j = (P01Polytope L).b i'}) :=
  fun L hL i =>
    facet_irredundant_of_single_tight_and_interior (P01Polytope L)
      (P01Polytope_strict_interior L) (P01Polytope_all_single_tight L hL i)

/-- **Theorem A3 (`0/1` Cartesian non-additivity, `L ≥ 8000`):**
    `P_{01}(L)` is a full-dimensional `0/1` polytope in `ℝ^{138 L + 336}` with `184 L + 488`
    irredundant facets, `xc(P_{01}(L)) = 184 L + 478`, and `xc(P_{01}(L) × P_{01}(L)) = 368 L + 955`. -/
theorem theorem_A3_zero_one_nonadditive :
    ∀ (L : ℕ), 8000 ≤ L →
      (∀ v j, (P01Polytope L).vert v j = 0 ∨ (P01Polytope L).vert v j = 1) ∧
      Module.finrank ℝ (vectorSpan ℝ (P01Polytope L).polySet) = 138 * L + 336 ∧
      (∀ i, HasSingleTightWitness (P01Polytope L) i) ∧
      xc (P01Polytope L) = 184 * L + 478 ∧
      xc ((P01Polytope L).prod (P01Polytope L)) = 368 * L + 955 ∧
      xc ((P01Polytope L).prod (P01Polytope L)) = 2 * xc (P01Polytope L) - 1 ∧
      xc ((P01Polytope L).prod (P01Polytope L)) < 2 * xc (P01Polytope L) := by
  intro L hL
  obtain ⟨hrk1, hrk2⟩ := theorem_A2_liu_M01_exact_ranks L hL
  have hxc1_raw : xc ((liuBipartiteSpec L).cubeWedgedFull (liu_binVerts_nonempty L)) =
      nonnegRank (liuEdgeSlack L) + 2 * (2 * (liuBipartiteSpec L).D0) :=
    theorem_A1_cubeWedged_xc ((liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L))
      (liuFullDim_strict_interior L) (fun r => liuFullDim_edge_single_tight L (by omega) r)
  have hxc2_raw : xc (((liuBipartiteSpec L).cubeWedgedFull (liu_binVerts_nonempty L)).prod
      ((liuBipartiteSpec L).cubeWedgedFull (liu_binVerts_nonempty L))) =
      nonnegRank (oneProduct (liuEdgeSlack L) (liuEdgeSlack L)) + 4 * (2 * (liuBipartiteSpec L).D0) :=
    theorem_A1_cubeWedged_xc_sq ((liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L))
      (liuFullDim_strict_interior L) (fun r => liuFullDim_edge_single_tight L (by omega) r)
  have hxc1 : xc (P01Polytope L) = 184 * L + 478 := by
    dsimp only [P01Polytope]
    rw [xc_cast (P01_dim_eq L) (P01_facets_eq L) (P01Verts_eq L), hxc1_raw, hrk1, liuSpec_D0]; omega
  have hxc2 : xc ((P01Polytope L).prod (P01Polytope L)) = 368 * L + 955 := by
    dsimp only [P01Polytope]
    rw [xc_prod_cast_self (P01_dim_eq L) (P01_facets_eq L) (P01Verts_eq L), hxc2_raw, hrk2, liuSpec_D0]; omega
  refine ⟨P01Polytope_verts_01 L,
    full_dim_of_strict_interior (P01Polytope L) (P01Polytope_strict_interior L),
    P01Polytope_all_single_tight L (by omega),
    hxc1, hxc2, ?_, ?_⟩
  · omega
  · omega

/-- Concrete `L = 8000` counterexample in `ℝ^{1,104,336}` (`1,472,488` facets, `xc = 1,472,478`,
    `xc(P × P) = 2,944,955`). -/
theorem theorem_A3_concrete_L8000 :
    (∀ v j, (P01Polytope 8000).vert v j = 0 ∨ (P01Polytope 8000).vert v j = 1) ∧
    Module.finrank ℝ (vectorSpan ℝ (P01Polytope 8000).polySet) = 1104336 ∧
    (∀ i, HasSingleTightWitness (P01Polytope 8000) i) ∧
    xc (P01Polytope 8000) = 1472478 ∧
    xc ((P01Polytope 8000).prod (P01Polytope 8000)) = 2944955 ∧
    xc ((P01Polytope 8000).prod (P01Polytope 8000)) < 2 * xc (P01Polytope 8000) := by
  have h := theorem_A3_zero_one_nonadditive 8000 le_rfl
  refine ⟨h.1, ?_, h.2.2.1, ?_, ?_, ?_⟩
  · have hdim : 138 * 8000 + 336 = 1104336 := by norm_num
    rw [h.2.1, hdim]
  · have hx : 184 * 8000 + 478 = 1472478 := by norm_num
    rw [h.2.2.2.1, hx]
  · have hx2 : 368 * 8000 + 955 = 2944955 := by norm_num
    rw [h.2.2.2.2.1, hx2]
  · exact h.2.2.2.2.2.2

private lemma lift_every_dimension_from_base {d0 I0 V0 : ℕ} (P0 : PolytopeRep d0 I0 V0)
    (h01 : ∀ v j, P0.vert v j = 0 ∨ P0.vert v j = 1)
    (hInt : HasStrictInterior P0)
    (hW : ∀ i, HasSingleTightWitness P0 i)
    (hxc_sq : xc (P0.prod P0) = 2 * xc P0 - 1)
    (hxc_pos : 1 ≤ xc P0)
    (N : ℕ) (hN : d0 ≤ N) :
    ∃ (I V : ℕ) (P : PolytopeRep N I V),
      (∀ v j, P.vert v j = 0 ∨ P.vert v j = 1) ∧
      Module.finrank ℝ (vectorSpan ℝ P.polySet) = N ∧
      (∀ i, HasSingleTightWitness P i) ∧
      I = I0 + 2 * (N - d0) ∧
      xc P = xc P0 + 2 * (N - d0) ∧
      xc (P.prod P) = 2 * xc P - 1 ∧
      xc (P.prod P) < 2 * xc P := by
  let k := N - d0
  have hd : d0 + k = N := by omega
  have ht0 : ∀ i, ∃ v, slackMatrix P0 i v = 0 := tight_of_singleTight P0 hW
  let Q : PolytopeRep N (I0 + 2 * k) (V0 * 2 ^ k) := (unitCubeProd P0 k).cast hd rfl rfl
  have h01_Q : ∀ v j, Q.vert v j = 0 ∨ Q.vert v j = 1 :=
    verts01_cast hd rfl rfl (unitCubeProd P0 k) (unitCubeProd_verts_01 P0 k h01)
  have hInt_Q : HasStrictInterior Q :=
    hasStrictInterior_cast hd rfl rfl (unitCubeProd P0 k) (hasStrictInterior_unitCubeProd P0 k hInt)
  have hW_Q : ∀ i, HasSingleTightWitness Q i :=
    hasSingleTightWitness_cast hd rfl rfl (unitCubeProd P0 k)
      (hasSingleTightWitness_unitCubeProd P0 k hInt hW)
  have hxc_Q : xc Q = xc P0 + 2 * k := by
    dsimp only [Q]
    rw [xc_cast hd rfl rfl, xc_unitCubeProd P0 k ht0]
  have hxc_Q2 : xc (Q.prod Q) = xc (P0.prod P0) + 4 * k := by
    dsimp only [Q]
    rw [xc_prod_cast_self hd rfl rfl, xc_unitCubeProd_sq P0 k ht0]
  refine ⟨I0 + 2 * k, V0 * 2 ^ k, Q, h01_Q, full_dim_of_strict_interior Q hInt_Q, hW_Q,
    rfl, hxc_Q, ?_, ?_⟩
  · omega
  · omega

/-- Full-dimensional `0/1` non-additivity across EVERY ambient dimension `N ≥ 1,104,336` via
    exact `[0, 1]`-prism lifting (`xc_unitCubeProd` / `xc_unitCubeProd_sq`). -/
theorem corollary_A3_every_dimension :
    ∀ (N : ℕ), 1104336 ≤ N →
      ∃ (I V : ℕ) (P : PolytopeRep N I V),
        (∀ v j, P.vert v j = 0 ∨ P.vert v j = 1) ∧
        Module.finrank ℝ (vectorSpan ℝ P.polySet) = N ∧
        (∀ i, HasSingleTightWitness P i) ∧
        I = 1472488 + 2 * (N - 1104336) ∧
        xc P = 1472478 + 2 * (N - 1104336) ∧
        xc (P.prod P) = 2 * xc P - 1 ∧
        xc (P.prod P) < 2 * xc P := by
  intro N hN
  have hA3 := theorem_A3_zero_one_nonadditive 8000 le_rfl
  have hconc := theorem_A3_concrete_L8000
  obtain ⟨I, V, P, h01, hfin, hW, hI, hxc, hsq, hlt⟩ :=
    lift_every_dimension_from_base (P01Polytope 8000) hA3.1 (P01Polytope_strict_interior 8000)
      hA3.2.2.1 hA3.2.2.2.2.2.1 (by omega) N (by omega)
  refine ⟨I, V, P, h01, hfin, hW, ?_, ?_, hsq, hlt⟩
  · omega
  · rw [hxc, hconc.2.2.2.1]

/-- Recursive `(k + 1)`-fold Cartesian power `P^{k + 1}`. -/
def polyPowSucc {d I V : ℕ} (P : PolytopeRep d I V) :
    (k : ℕ) → PolytopeRep ((k + 1) * d) ((k + 1) * I) (V ^ (k + 1))
  | 0 => P.cast (by ring) (by ring) (by simp)
  | k + 1 => ((polyPowSucc P k).prod P).cast (by ring) (by ring) (Nat.pow_succ V (k + 1)).symm

private lemma polyPowSucc_verts_01 {d I V : ℕ} (P : PolytopeRep d I V)
    (h01 : ∀ v j, P.vert v j = 0 ∨ P.vert v j = 1) (k : ℕ) :
    ∀ v j, (polyPowSucc P k).vert v j = 0 ∨ (polyPowSucc P k).vert v j = 1 := by
  induction k with
  | zero => exact verts01_cast (by ring) (by ring) (by simp) P h01
  | succ k ih =>
    refine verts01_cast (by ring) (by ring) (Nat.pow_succ V (k + 1)).symm
      ((polyPowSucc P k).prod P) fun v j => ?_
    dsimp only [PolytopeRep.prod]
    cases finSumFinEquiv.symm j with
    | inl j₁ => exact ih _ j₁
    | inr j₂ => exact h01 _ j₂

private lemma polyPowSucc_strict_interior {d I V : ℕ} (P : PolytopeRep d I V)
    (hInt : HasStrictInterior P) (k : ℕ) :
    HasStrictInterior (polyPowSucc P k) := by
  induction k with
  | zero => exact hasStrictInterior_cast (by ring) (by ring) (by simp) P hInt
  | succ k ih =>
    exact hasStrictInterior_cast (by ring) (by ring) (Nat.pow_succ V (k + 1)).symm
      ((polyPowSucc P k).prod P) (hasStrictInterior_prod _ _ ih hInt)

private lemma polyPowSucc_all_single_tight {d I V : ℕ} (P : PolytopeRep d I V)
    (hInt : HasStrictInterior P) (hW : ∀ i, HasSingleTightWitness P i) (k : ℕ) :
    ∀ i, HasSingleTightWitness (polyPowSucc P k) i := by
  induction k with
  | zero => exact hasSingleTightWitness_cast (by ring) (by ring) (by simp) P hW
  | succ k ih =>
    exact hasSingleTightWitness_cast (by ring) (by ring) (Nat.pow_succ V (k + 1)).symm
      ((polyPowSucc P k).prod P)
      (hasSingleTightWitness_prod _ _ (polyPowSucc_strict_interior P hInt k) hInt ih hW)

private lemma polyPowSucc_tight {d I V : ℕ} (P : PolytopeRep d I V)
    (ht : ∀ i, ∃ v, slackMatrix P i v = 0) (k : ℕ) :
    ∀ i, ∃ v, slackMatrix (polyPowSucc P k) i v = 0 := by
  induction k with
  | zero => exact tight_cast (by ring) (by ring) (by simp) P ht
  | succ k ih =>
    refine tight_cast (by ring) (by ring) (Nat.pow_succ V (k + 1)).symm
      ((polyPowSucc P k).prod P) fun i' => ?_
    rcases hi : finSumFinEquiv.symm i' with i₁ | i₂
    · obtain ⟨v₁, hv₁⟩ := ih i₁
      refine ⟨finProdFinEquiv (v₁, ⟨0, P.nonempty_V⟩), ?_⟩
      have hie : i' = finSumFinEquiv (Sum.inl i₁) := by rw [← hi]; simp
      rw [hie]; exact (congr_fun (congr_fun (slackMatrix_prod_submatrix (polyPowSucc P k) P)
        (Sum.inl i₁)) (v₁, ⟨0, P.nonempty_V⟩)).trans hv₁
    · obtain ⟨v₂, hv₂⟩ := ht i₂
      let v₁ : Fin (V ^ (k + 1)) := ⟨0, (polyPowSucc P k).nonempty_V⟩
      refine ⟨finProdFinEquiv (v₁, v₂), ?_⟩
      have hie : i' = finSumFinEquiv (Sum.inr i₂) := by rw [← hi]; simp
      rw [hie]; exact (congr_fun (congr_fun (slackMatrix_prod_submatrix (polyPowSucc P k) P)
        (Sum.inr i₂)) (v₁, v₂)).trans hv₂

private lemma xc_polyPowSucc_one {d I V : ℕ} (P : PolytopeRep d I V)
    (ht : ∀ i, ∃ v, slackMatrix P i v = 0) :
    xc (polyPowSucc P 1) = xc (P.prod P) := by
  have : Nonempty (Fin V) := ⟨⟨0, P.nonempty_V⟩⟩
  have : Nonempty (Fin (V ^ 1)) := ⟨⟨0, (polyPowSucc P 0).nonempty_V⟩⟩
  have h0I : (0 + 1) * I = I := by ring
  have h0V : V ^ (0 + 1) = V := by simp
  have hp1 : polyPowSucc P 1 = ((polyPowSucc P 0).prod P).cast (by ring) (by ring) (Nat.pow_succ V 1).symm := rfl
  have hp0 : (slackMatrix (polyPowSucc P 0)).submatrix (Fin.cast h0I.symm) (Fin.cast h0V.symm) =
      slackMatrix P := by
    ext a b
    dsimp only [Matrix.submatrix_apply, polyPowSucc]
    rw [slackMatrix_cast]
    exact congrArg₂ (slackMatrix P) (Fin.ext rfl) (Fin.ext rfl)
  have hsub : (oneProduct (slackMatrix (polyPowSucc P 0)) (slackMatrix P)).submatrix
      (Equiv.sumCongr (finCongr h0I.symm) (Equiv.refl _))
      (Equiv.prodCongr (finCongr h0V.symm) (Equiv.refl _)) =
      oneProduct (slackMatrix P) (slackMatrix P) := by
    change (oneProduct (slackMatrix (polyPowSucc P 0)) (slackMatrix P)).submatrix
        (Sum.map (Fin.cast h0I.symm) id) (Prod.map (Fin.cast h0V.symm) id) = _
    rw [← oneProduct_submatrix, hp0, Matrix.submatrix_id_id]
  have hrk1 : nonnegRank (oneProduct (slackMatrix (polyPowSucc P 0)) (slackMatrix P)) =
      nonnegRank (oneProduct (slackMatrix P) (slackMatrix P)) := by
    rw [← hsub, nonnegRank_equiv_congr]
  rw [hp1, xc_cast, xc_prod_eq_nonnegRank_oneProduct _ _ (Or.inr (polyPowSucc_tight P ht 0)) (Or.inr ht),
    hrk1, ← xc_prod_eq_nonnegRank_oneProduct P P (Or.inr ht) (Or.inr ht)]

private lemma xc_polyPowSucc_add_two {d I V : ℕ} (P : PolytopeRep d I V)
    (ht : ∀ i, ∃ v, slackMatrix P i v = 0) (k : ℕ) :
    xc (polyPowSucc P (k + 2)) ≤ xc (polyPowSucc P k) + xc (P.prod P) := by
  have ht_k := polyPowSucc_tight P ht k
  have ht_sk := polyPowSucc_tight P ht (k + 1)
  have : Nonempty (Fin V) := ⟨⟨0, P.nonempty_V⟩⟩
  have : Nonempty (Fin (V ^ (k + 1))) := ⟨⟨0, (polyPowSucc P k).nonempty_V⟩⟩
  have : Nonempty (Fin (V ^ (k + 2))) := ⟨⟨0, (polyPowSucc P (k + 1)).nonempty_V⟩⟩
  have h1 : xc (polyPowSucc P (k + 2)) =
      nonnegRank (oneProduct (slackMatrix (polyPowSucc P (k + 1))) (slackMatrix P)) := by
    dsimp only [polyPowSucc]
    rw [xc_cast]
    exact xc_prod_eq_nonnegRank_oneProduct (polyPowSucc P (k + 1)) P (Or.inr ht_sk) (Or.inr ht)
  have hI' : (k + 1) * I + I = (k + 1 + 1) * I := by ring
  have hV' : V ^ (k + 1) * V = V ^ (k + 1 + 1) := (Nat.pow_succ V (k + 1)).symm
  let eR : Fin ((k + 1) * I) ⊕ Fin I ≃ Fin ((k + 1 + 1) * I) :=
    finSumFinEquiv.trans (finCongr hI')
  let eC : Fin (V ^ (k + 1)) × Fin V ≃ Fin (V ^ (k + 1 + 1)) :=
    finProdFinEquiv.trans (finCongr hV')
  have hsub_inner : (slackMatrix (polyPowSucc P (k + 1))).submatrix eR eC =
      oneProduct (slackMatrix (polyPowSucc P k)) (slackMatrix P) := by
    ext i ⟨v₁, v₂⟩
    dsimp only [Matrix.submatrix_apply, polyPowSucc, eR, eC, Equiv.trans_apply, finCongr_apply]
    rw [slackMatrix_cast]
    change slackMatrix ((polyPowSucc P k).prod P)
        (Fin.cast hI'.symm (Fin.cast hI' (finSumFinEquiv i)))
        (Fin.cast hV'.symm (Fin.cast hV' (finProdFinEquiv (v₁, v₂)))) =
      oneProduct (slackMatrix (polyPowSucc P k)) (slackMatrix P) i (v₁, v₂)
    rw [← congr_fun (congr_fun (slackMatrix_prod_submatrix (polyPowSucc P k) P) i) (v₁, v₂)]
    exact congrArg₂ (slackMatrix ((polyPowSucc P k).prod P)) (Fin.ext rfl) (Fin.ext rfl)
  have hsub_outer : (oneProduct (slackMatrix (polyPowSucc P (k + 1))) (slackMatrix P)).submatrix
      (Equiv.sumCongr eR (Equiv.refl (Fin I)))
      (Equiv.prodCongr eC (Equiv.refl (Fin V))) =
      oneProduct (oneProduct (slackMatrix (polyPowSucc P k)) (slackMatrix P)) (slackMatrix P) := by
    change (oneProduct (slackMatrix (polyPowSucc P (k + 1))) (slackMatrix P)).submatrix
        (Sum.map eR id) (Prod.map eC id) = _
    rw [← oneProduct_submatrix, hsub_inner, Matrix.submatrix_id_id]
  have hrk_shift : nonnegRank (oneProduct (slackMatrix (polyPowSucc P (k + 1))) (slackMatrix P)) =
      nonnegRank (oneProduct (oneProduct (slackMatrix (polyPowSucc P k)) (slackMatrix P)) (slackMatrix P)) := by
    rw [← hsub_outer, nonnegRank_equiv_congr]
  rw [h1, hrk_shift, nonnegRank_oneProduct_assoc]
  have hle := nonnegRank_oneProduct_le (slackMatrix (polyPowSucc P k))
    (oneProduct (slackMatrix P) (slackMatrix P))
    (slackMatrix_nonneg _) (oneProduct_nonneg (slackMatrix_nonneg _) (slackMatrix_nonneg _))
  rw [yannakakis_xc_eq_nonnegRank (polyPowSucc P k) (Or.inr ht_k),
    xc_prod_eq_nonnegRank_oneProduct P P (Or.inr ht) (Or.inr ht)]
  exact hle

/-- **Unbounded savings & asymptotic ratio `< 1` across powers `P_{01}(L)^n` (`n ≥ 2`):**
    every power `P_{01}(L)^{2m}` is full-dimensional `0/1` with saving `≥ m` and ratio `≤ 1 - 1/(2 xc(P)) < 1`. -/
theorem corollary_A3_powers_and_asymptotic :
    ∀ (L : ℕ), 8000 ≤ L →
      (∀ (n : ℕ), 2 ≤ n →
        (∀ v j, (polyPowSucc (P01Polytope L) (n - 1)).vert v j = 0 ∨
                (polyPowSucc (P01Polytope L) (n - 1)).vert v j = 1) ∧
        Module.finrank ℝ (vectorSpan ℝ (polyPowSucc (P01Polytope L) (n - 1)).polySet) =
          n * (138 * L + 336) ∧
        (∀ i, HasSingleTightWitness (polyPowSucc (P01Polytope L) (n - 1)) i) ∧
        xc (polyPowSucc (P01Polytope L) (n - 1)) ≤ n * xc (P01Polytope L) - n / 2) ∧
      (∀ (m : ℕ), 1 ≤ m →
        xc (polyPowSucc (P01Polytope L) (2 * m - 1)) + m ≤ (2 * m) * xc (P01Polytope L) ∧
        (xc (polyPowSucc (P01Polytope L) (2 * m - 1)) : ℝ) / ((2 * m : ℝ) * (xc (P01Polytope L) : ℝ)) ≤
          1 - 1 / (2 * (xc (P01Polytope L) : ℝ)) ∧
        1 - 1 / (2 * (xc (P01Polytope L) : ℝ)) < 1) := by
  intro L hL
  let P := P01Polytope L
  have hA3 := theorem_A3_zero_one_nonadditive L hL
  have hInt : HasStrictInterior P := P01Polytope_strict_interior L
  have hW : ∀ i, HasSingleTightWitness P i := hA3.2.2.1
  have ht : ∀ i, ∃ v, slackMatrix P i v = 0 := tight_of_singleTight P hW
  have hxc : xc P = 184 * L + 478 := hA3.2.2.2.1
  have hxc_sq : xc (P.prod P) = 2 * xc P - 1 := hA3.2.2.2.2.2.1
  have hbound : ∀ k : ℕ,
      xc (polyPowSucc P k) ≤ (k + 1) * xc P - (k + 1) / 2 ∧
      xc (polyPowSucc P (k + 1)) ≤ (k + 2) * xc P - (k + 2) / 2 := fun k => by
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · have : polyPowSucc P 0 = P.cast (by ring) (by ring) (by simp) := rfl
        rw [this, xc_cast]; omega
      · have h1_exact : xc (polyPowSucc P 1) = 2 * xc P - 1 :=
          (xc_polyPowSucc_one P ht).trans hxc_sq
        have h1_rhs : (0 + 2) * xc P - (0 + 2) / 2 = 2 * xc P - 1 := by
          rw [show (0 + 2 : ℕ) = 2 by rfl, show (2 : ℕ) / 2 = 1 by rfl]
        change xc (polyPowSucc P 1) ≤ (0 + 2) * xc P - (0 + 2) / 2
        rw [h1_exact, h1_rhs]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h2 := xc_polyPowSucc_add_two P ht k
      have hk := ih.1
      have h_mul : (k + 1 + 2) * xc P = (k + 1) * xc P + 2 * xc P := by ring
      have h_div : (k + 1) / 2 + 1 = (k + 1 + 2) / 2 := by omega
      have hk_le : (k + 1) / 2 ≤ (k + 1) * xc P :=
        (Nat.div_le_self (k + 1) 2).trans (Nat.le_mul_of_pos_right (k + 1) (by omega))
      have h2xc : 1 ≤ 2 * xc P := by omega
      calc xc (polyPowSucc P (k + 1 + 1))
          ≤ xc (polyPowSucc P k) + xc (P.prod P) := h2
        _ ≤ ((k + 1) * xc P - (k + 1) / 2) + (2 * xc P - 1) := by omega
        _ = (k + 1 + 2) * xc P - (k + 1 + 2) / 2 := by omega
  refine ⟨fun n hn => ?_, fun m hm => ?_⟩
  · have hdim : n * (138 * L + 336) = ((n - 1) + 1) * (138 * L + 336) := by
      congr 1; omega
    have hfin := full_dim_of_strict_interior (polyPowSucc P (n - 1))
      (polyPowSucc_strict_interior P hInt (n - 1))
    have hbd := (hbound (n - 1)).1
    have h_eq : (n - 1 + 1) * xc P - (n - 1 + 1) / 2 = n * xc P - n / 2 := by
      rw [show n - 1 + 1 = n by omega]
    exact ⟨polyPowSucc_verts_01 P hA3.1 (n - 1), hfin.trans hdim.symm,
      polyPowSucc_all_single_tight P hInt hW (n - 1), hbd.trans_eq h_eq⟩
  · have hbd := (hbound (2 * m - 1)).1
    have h_eq : (2 * m - 1 + 1) = 2 * m := by omega
    have h_half : (2 * m) / 2 = m := by omega
    have h_rhs : (2 * m - 1 + 1) * xc P - (2 * m - 1 + 1) / 2 = 2 * m * xc P - m := by
      rw [h_eq, h_half]
    have hbd2 : xc (polyPowSucc P (2 * m - 1)) ≤ 2 * m * xc P - m := hbd.trans_eq h_rhs
    have hm_le : m ≤ (2 * m) * xc P :=
      (by omega : m ≤ 2 * m).trans (Nat.le_mul_of_pos_right (2 * m) (by omega))
    have h_sav : xc (polyPowSucc P (2 * m - 1)) + m ≤ (2 * m) * xc P := by omega
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hxcR : (0 : ℝ) < (xc P : ℝ) := by exact_mod_cast (by omega : 0 < xc P)
    have hden_pos : (0 : ℝ) < (2 * m : ℝ) * (xc P : ℝ) := by positivity
    have h_real : (xc (polyPowSucc P (2 * m - 1)) : ℝ) ≤
        (2 * m : ℝ) * (xc P : ℝ) - (m : ℝ) := by
      have hcast : ((xc (polyPowSucc P (2 * m - 1)) + m : ℕ) : ℝ) ≤ (((2 * m) * xc P : ℕ) : ℝ) := by
        exact_mod_cast h_sav
      push_cast at hcast
      linarith
    have hratio : (xc (polyPowSucc P (2 * m - 1)) : ℝ) / ((2 * m : ℝ) * (xc P : ℝ)) ≤
        1 - 1 / (2 * (xc P : ℝ)) := by
      calc (xc (polyPowSucc P (2 * m - 1)) : ℝ) / ((2 * m : ℝ) * (xc P : ℝ))
          ≤ ((2 * m : ℝ) * (xc P : ℝ) - (m : ℝ)) / ((2 * m : ℝ) * (xc P : ℝ)) :=
            div_le_div_of_nonneg_right h_real hden_pos.le
        _ = 1 - 1 / (2 * (xc P : ℝ)) := by
            field_simp
    have hlt1 : 1 - 1 / (2 * (xc P : ℝ)) < 1 := by
      have : (0 : ℝ) < 1 / (2 * (xc P : ℝ)) := by positivity
      linarith
    exact ⟨h_sav, hratio, hlt1⟩

end TheoremA3AndCorollaries

end Phase6Mathlib.ZeroOneXC
