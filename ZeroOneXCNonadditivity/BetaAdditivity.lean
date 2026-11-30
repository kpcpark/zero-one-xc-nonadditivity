import ZeroOneXCNonadditivity.ProductNonnegRank

/-!
# Phase 6 Sprint 10 (Module 2): Zero-Density `β`-Additivity & Structural Classes

## [PRIMARY_SOURCE_ANCHOR]
- **`arXiv:2611.33631v2` (Minhao Liu, 2026-11-27, *Unbounded savings in the extension complexity
  of Cartesian products*):**
  - Repository commit: `chineseschrodingercat/product-extension-complexity@99a059b98d06e1b912bb033b56314121024c9040`.
  - **Theorem 3** (*Transfer by facet wedges*): $\mathrm{xc}(\widehat{Q}) = \mathrm{rk}_+ M + 2k$.
  - **Section 6 (`§6.1`):** Graph $\Gamma_2$, small targets $v_T$ ($T \in \binom{[4]}{2}$),
    star shifts $\Lambda g_{(e,c)}$, $W_2(\Lambda)$, and $M_{(2,n)} = W_2(\Lambda)^{[n]}$ lifting to $U_n$.
  - **Section 7.3 (*Open questions*, Q2 & Q3):** Infimum $\mathrm{xc}(U \times V)/(\mathrm{xc}(U)+\mathrm{xc}(V))$
    and additivity for 0/1 polytopes / matroid base polytopes under direct sum.
- **Grande–Padrol–Sanyal (DCG 2018, `arXiv:1601.02416v2`, Theorem 1.1):** Exact balanced hypersimplex
  $\mathrm{xc}(\Delta_{2k, k}) = 4k$ ($k \ge 3$), $\Delta_{4,2} = 6$, $\Delta_{2,1} = 2$.

## Module 2 Scope (`Phase6Mathlib.ZeroOneXC`)
1. Column zero-density `zeroDensity M` via primal distributions and dual row weights.
2. Survival inequalities, Theorem B1(a) exact additivity (`β₁ + β₂ ≥ 1`), Theorem B1(b) parameterized
   lower bounds (`β₁ + β₂ ≤ 1`, clarifying Liu Q2 remains open), and `zeroDensity_oneProduct_eq_min`.
3. Theorem B2 & Corollary B3: antipodal facet-covers (`[0,1]^d`, `◊_d`, `Δ_{2k,k}`), hypersimplices
   `Δ_{n,k}` & `Δ_{5,2}`, regular hexagon counterexample (`β = 1/3 < 1/2`), bipyramids (`β ≥ 1/2` &
   `bipyr(Δ_2) = 2/3`), dual free sums, and Liu `W_2(Λ)` / `M_{(2,n)}` / `U_n^2` self-additivity.
-/

namespace Phase6Mathlib.ZeroOneXC

open Finset Matrix

/-! ## Section 1: Zero-Density `β(M)` & Dual Bounds -/

section ZeroDensityCore

/-- Probability distribution on a finite index set `C`. -/
def IsProbDist {C : Type*} [Fintype C] (μ : C → ℝ) : Prop :=
  (∀ j, 0 ≤ μ j) ∧ ∑ j : C, μ j = 1

/-- Total `μ`-weight of zero entries in row `i` of `M`. -/
noncomputable def rowZeroWeight {R C : Type*} [Fintype C] (M : Matrix R C ℝ) (μ : C → ℝ) (i : R) : ℝ :=
  ∑ j : C, if M i j = 0 then μ j else 0

lemma rowZeroWeight_le_one {R C : Type*} [Fintype C] (M : Matrix R C ℝ)
    {μ : C → ℝ} (hμ : IsProbDist μ) (i : R) :
    rowZeroWeight M μ i ≤ 1 := by
  calc
    rowZeroWeight M μ i = ∑ j : C, if M i j = 0 then μ j else 0 := rfl
    _ ≤ ∑ j : C, μ j := Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact le_rfl
      · exact hμ.1 j
    _ = 1 := hμ.2

lemma rowZeroWeight_nonneg {R C : Type*} [Fintype C] (M : Matrix R C ℝ)
    {μ : C → ℝ} (hμ : IsProbDist μ) (i : R) :
    0 ≤ rowZeroWeight M μ i :=
  Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hμ.1 j; exact le_rfl]

/-- Feasibility set for `zeroDensity M`. -/
def zeroDensitySet {R C : Type*} [Fintype C] (M : Matrix R C ℝ) : Set ℝ :=
  { β : ℝ | ∃ μ : C → ℝ, IsProbDist μ ∧ ∀ i, (∃ j, M i j ≠ 0) → β ≤ rowZeroWeight M μ i }

/-- Column zero-density `β(M)` over nonzero rows of `M`. -/
noncomputable def zeroDensity {R C : Type*} [Fintype C] (M : Matrix R C ℝ) : ℝ :=
  sSup (zeroDensitySet M)

lemma zeroDensitySet_nonempty {R C : Type*} [Fintype C] [Nonempty C] (M : Matrix R C ℝ) :
    (0 : ℝ) ∈ zeroDensitySet M := by
  classical
  let j₀ : C := Classical.arbitrary C
  let μ₀ : C → ℝ := fun j => if j = j₀ then 1 else 0
  have hμ₀ : IsProbDist μ₀ := ⟨fun j => by dsimp only [μ₀]; split_ifs <;> norm_num, by simp [μ₀]⟩
  exact ⟨μ₀, hμ₀, fun i _ => rowZeroWeight_nonneg M hμ₀ i⟩

lemma zeroDensitySet_bddAbove {R C : Type*} [Fintype C] (M : Matrix R C ℝ)
    (hnz : ∃ i j, M i j ≠ 0) : BddAbove (zeroDensitySet M) := by
  rcases hnz with ⟨i₀, j₀, hij⟩
  refine ⟨1, ?_⟩
  rintro β ⟨μ, hμ, hrow⟩
  exact (hrow i₀ ⟨j₀, hij⟩).trans (rowZeroWeight_le_one M hμ i₀)

theorem zeroDensity_nonneg :
    ∀ {R C : Type*} [Fintype C] [Nonempty C] (M : Matrix R C ℝ),
      (∃ i j, M i j ≠ 0) → 0 ≤ zeroDensity M := by
  intro R C _ _ M hnz
  exact le_csSup (zeroDensitySet_bddAbove M hnz) (zeroDensitySet_nonempty M)

theorem zeroDensity_le_one :
    ∀ {R C : Type*} [Fintype C] [Nonempty C] (M : Matrix R C ℝ),
      (∃ i j, M i j ≠ 0) → zeroDensity M ≤ 1 := by
  intro R C _ _ M hnz
  rcases hnz with ⟨i₀, j₀, hij⟩
  exact csSup_le ⟨0, zeroDensitySet_nonempty M⟩ fun β ⟨μ, hμ, hrow⟩ =>
    (hrow i₀ ⟨j₀, hij⟩).trans (rowZeroWeight_le_one M hμ i₀)

theorem le_zeroDensity_of_witness :
    ∀ {R C : Type*} [Fintype C] (M : Matrix R C ℝ) (μ : C → ℝ) (β : ℝ),
      (∃ i j, M i j ≠ 0) → IsProbDist μ →
      (∀ i, (∃ j, M i j ≠ 0) → β ≤ rowZeroWeight M μ i) →
      β ≤ zeroDensity M := by
  intro R C _ M μ β hnz hμ hrow
  exact le_csSup (zeroDensitySet_bddAbove M hnz) ⟨μ, hμ, hrow⟩

theorem zeroDensity_le_of_dual :
    ∀ {R C : Type*} [Fintype R] [Fintype C] [Nonempty C] (M : Matrix R C ℝ)
      (w : R → ℝ) (γ : ℝ),
      (∀ i, 0 ≤ w i) → ∑ i : R, w i = 1 →
      (∀ i, 0 < w i → ∃ j, M i j ≠ 0) →
      (∀ j, (∑ i : R, if M i j = 0 then w i else 0) ≤ γ) →
      zeroDensity M ≤ γ := by
  intro R C _ _ _ M w γ hw0 hw1 hwnz hcol
  refine csSup_le ⟨0, zeroDensitySet_nonempty M⟩ fun β ⟨μ, hμ, hrow⟩ => ?_
  have hbound : ∀ i : R, w i * β ≤ w i * rowZeroWeight M μ i := by
    intro i
    rcases lt_or_eq_of_le (hw0 i) with hi | hi
    · exact mul_le_mul_of_nonneg_left (hrow i (hwnz i hi)) hi.le
    · simp [← hi]
  have hsum : β ≤ ∑ i : R, w i * rowZeroWeight M μ i := by
    have h1 : β = ∑ i : R, w i * β := by
      rw [← Finset.sum_mul, hw1, one_mul]
    rw [h1]
    exact Finset.sum_le_sum fun i _ => hbound i
  have hswap : (∑ i : R, w i * rowZeroWeight M μ i) =
      ∑ j : C, μ j * (∑ i : R, if M i j = 0 then w i else 0) := by
    simp only [rowZeroWeight, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc
    β ≤ ∑ i : R, w i * rowZeroWeight M μ i := hsum
    _ = ∑ j : C, μ j * (∑ i : R, if M i j = 0 then w i else 0) := hswap
    _ ≤ ∑ j : C, μ j * γ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hcol j) (hμ.1 j)
    _ = γ := by rw [← Finset.sum_mul, hμ.2, one_mul]

theorem zeroDensity_equiv_congr :
    ∀ {R₁ C₁ R₂ C₂ : Type*} [Fintype C₁] [Fintype C₂]
      (M : Matrix R₁ C₁ ℝ) (eR : R₂ ≃ R₁) (eC : C₂ ≃ C₁),
      zeroDensity (M.submatrix eR eC) = zeroDensity M := by
  intro R₁ C₁ R₂ C₂ _ _ M eR eC
  have hset : zeroDensitySet (M.submatrix eR eC) = zeroDensitySet M := by
    ext β
    constructor
    · rintro ⟨μ₂, ⟨hμ0, hμ1⟩, hrow⟩
      refine ⟨fun j₁ => μ₂ (eC.symm j₁), ⟨fun j₁ => hμ0 _, ?_⟩, fun i₁ ⟨j₁, hij⟩ => ?_⟩
      · exact (Fintype.sum_equiv eC.symm _ μ₂ (fun _ => rfl)).trans hμ1
      · have hw : rowZeroWeight M (fun j₁ => μ₂ (eC.symm j₁)) i₁ =
            rowZeroWeight (M.submatrix eR eC) μ₂ (eR.symm i₁) := by
          dsimp only [rowZeroWeight]
          exact (Fintype.sum_equiv eC
            (fun j₂ => if (M.submatrix eR eC) (eR.symm i₁) j₂ = 0 then μ₂ j₂ else 0)
            (fun j₁ => if M i₁ j₁ = 0 then μ₂ (eC.symm j₁) else 0)
            (fun j₂ => by
              simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply])).symm
        rw [hw]
        exact hrow (eR.symm i₁) ⟨eC.symm j₁, by simpa [Matrix.submatrix_apply] using hij⟩
    · rintro ⟨μ₁, ⟨hμ0, hμ1⟩, hrow⟩
      refine ⟨fun j₂ => μ₁ (eC j₂), ⟨fun j₂ => hμ0 _, ?_⟩, fun i₂ ⟨j₂, hij⟩ => ?_⟩
      · exact (Fintype.sum_equiv eC _ μ₁ (fun _ => rfl)).trans hμ1
      · have hw : rowZeroWeight (M.submatrix eR eC) (fun j₂ => μ₁ (eC j₂)) i₂ =
            rowZeroWeight M μ₁ (eR i₂) := by
          dsimp only [rowZeroWeight]
          exact Fintype.sum_equiv eC
            (fun j₂ => if (M.submatrix eR eC) i₂ j₂ = 0 then μ₁ (eC j₂) else 0)
            (fun j₁ => if M (eR i₂) j₁ = 0 then μ₁ j₁ else 0)
            (fun j₂ => by
              simp only [Matrix.submatrix_apply]
              by_cases h : M (eR i₂) (eC j₂) = 0 <;> simp [h])
        rw [hw]
        exact hrow (eR i₂) ⟨eC j₂, by simpa [Matrix.submatrix_apply] using hij⟩
  simp [zeroDensity, hset]

end ZeroDensityCore

/-! ## Section 2: Survival Inequalities, Theorem B1(a)/(b), & `β(A ⊗_1 B) = min` -/

section BetaAdditivityThm

private lemma nonnegRank_le_card_of_subset_decomp {R C : Type*} {M : Matrix R C ℝ} {r : ℕ}
    (S : Finset (Fin r)) (U : Fin r → R → ℝ) (V : Fin r → C → ℝ)
    (hU : ∀ k i, 0 ≤ U k i) (hV : ∀ k j, 0 ≤ V k j)
    (hdecomp : ∀ i j, ∑ k ∈ S, U k i * V k j = M i j) :
    nonnegRank M ≤ S.card := by
  let e := S.equivFin
  refine nonnegRank_le_of_fact ⟨fun k i => U (e.symm k).1 i, fun k j => V (e.symm k).1 j,
    fun k i => hU _ i, fun k j => hV _ j, fun i j => ?_⟩
  rw [← hdecomp i j]
  exact Finset.sum_bij (fun k _ => (e.symm k).1) (fun k _ => (e.symm k).2)
    (fun k₁ _ k₂ _ h => e.symm.injective (Subtype.ext h))
    (fun x hx => ⟨e ⟨x, hx⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)

private lemma oneProduct_left_survival_bound
    {R₁ C₁ R₂ C₂ : Type*} [Fintype R₁] [Fintype R₂] [Fintype C₁] [Fintype C₂]
    [Nonempty C₁] [Nonempty C₂]
    (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ) {r : ℕ}
    (F : NonnegFact (oneProduct A B) r)
    (KA KAB : Finset (Fin r))
    (hKA : KA = Finset.univ.filter (fun k : Fin r =>
      (∃ i₁, 0 < F.U k (Sum.inl i₁)) ∧ ¬ (∃ i₂, 0 < F.U k (Sum.inr i₂)) ∧ (∃ c, 0 < F.V k c)))
    (hKAB : KAB = Finset.univ.filter (fun k : Fin r =>
      (∃ i₁, 0 < F.U k (Sum.inl i₁)) ∧ (∃ i₂, 0 < F.U k (Sum.inr i₂)) ∧ (∃ c, 0 < F.V k c))) :
    (nonnegRank A : ℝ) ≤ (KA.card : ℝ) + (1 - zeroDensity B) * (KAB.card : ℝ) := by
  classical
  subst hKA hKAB
  set KA' := Finset.univ.filter fun k : Fin r =>
    (∃ i₁, 0 < F.U k (Sum.inl i₁)) ∧ ¬ (∃ i₂, 0 < F.U k (Sum.inr i₂)) ∧ (∃ c, 0 < F.V k c)
  set KAB' := Finset.univ.filter fun k : Fin r =>
    (∃ i₁, 0 < F.U k (Sum.inl i₁)) ∧ (∃ i₂, 0 < F.U k (Sum.inr i₂)) ∧ (∃ c, 0 < F.V k c)
  have hDisj : Disjoint KA' KAB' := Finset.disjoint_left.mpr fun k hkA hkAB => by
    simp only [KA', KAB', Finset.mem_filter] at hkA hkAB
    exact hkA.2.2.1 hkAB.2.2.1
  have hbetaB : ∀ β₂ ∈ zeroDensitySet B,
      (nonnegRank A : ℝ) ≤ (KA'.card : ℝ) + (1 - β₂) * (KAB'.card : ℝ) := by
    rintro β₂ ⟨μ₂, hμ₂, hrow₂⟩
    let Surv₂ : C₂ → Finset (Fin r) := fun j₂ =>
      KAB'.filter fun k => ∀ i₂ : R₂, 0 < F.U k (Sum.inr i₂) → B i₂ j₂ ≠ 0
    have hslice : ∀ j₂ : C₂, (nonnegRank A : ℝ) ≤ (KA'.card : ℝ) + ((Surv₂ j₂).card : ℝ) := by
      intro j₂
      have hfact : ∀ i₁ j₁, ∑ k ∈ KA' ∪ Surv₂ j₂, F.U k (Sum.inl i₁) * F.V k (j₁, j₂) = A i₁ j₁ := by
        intro i₁ j₁
        have hdec := F.decomp (Sum.inl i₁) (j₁, j₂)
        simp only [oneProduct_inl] at hdec
        rw [← hdec]
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hkmem => ?_
        by_cases hkA : ∃ i₁', 0 < F.U k (Sum.inl i₁')
        · by_cases hkV : ∃ c, 0 < F.V k c
          · by_cases hkB : ∃ i₂', 0 < F.U k (Sum.inr i₂')
            · have hkAB : k ∈ KAB' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkA, hkB, hkV⟩
              have hkns : k ∉ Surv₂ j₂ := fun h => hkmem (Finset.mem_union_right _ h)
              simp only [Surv₂, Finset.mem_filter, hkAB, true_and, not_forall, not_ne_iff] at hkns
              rcases hkns with ⟨i₂, hi₂U, hi₂B⟩
              have hzero : F.U k (Sum.inr i₂) * F.V k (j₁, j₂) = 0 := by
                have hdecB := F.decomp (Sum.inr i₂) (j₁, j₂)
                rw [oneProduct_inr, hi₂B] at hdecB
                exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
                  mul_nonneg (F.U_nonneg t _) (F.V_nonneg t _))).mp hdecB k (Finset.mem_univ k)
              have hVk0 : F.V k (j₁, j₂) = 0 := (mul_eq_zero.mp hzero).resolve_left hi₂U.ne'
              simp [hVk0]
            · exact False.elim (hkmem (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkA, hkB, hkV⟩)))
          · have hkV0 : F.V k (j₁, j₂) = 0 := by
              by_contra hc
              exact hkV ⟨(j₁, j₂), lt_of_le_of_ne (F.V_nonneg k (j₁, j₂)) (Ne.symm hc)⟩
            simp [hkV0]
        · have hkU0 : F.U k (Sum.inl i₁) = 0 := by
            by_contra hu
            exact hkA ⟨i₁, lt_of_le_of_ne (F.U_nonneg k (Sum.inl i₁)) (Ne.symm hu)⟩
          simp [hkU0]
      have hrank := nonnegRank_le_card_of_subset_decomp (KA' ∪ Surv₂ j₂)
        (fun k i₁ => F.U k (Sum.inl i₁)) (fun k j₁ => F.V k (j₁, j₂))
        (fun k _ => F.U_nonneg k _) (fun k _ => F.V_nonneg k _) hfact
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hDisj)] at hrank
      exact_mod_cast hrank
    have havg : (nonnegRank A : ℝ) ≤ (KA'.card : ℝ) + ∑ j₂ : C₂, μ₂ j₂ * ((Surv₂ j₂).card : ℝ) := by
      have h1 : (nonnegRank A : ℝ) = ∑ j₂ : C₂, μ₂ j₂ * (nonnegRank A : ℝ) := by
        rw [← Finset.sum_mul, hμ₂.2, one_mul]
      have h2 : (∑ j₂ : C₂, μ₂ j₂ * ((KA'.card : ℝ) + ((Surv₂ j₂).card : ℝ))) =
          (KA'.card : ℝ) + ∑ j₂ : C₂, μ₂ j₂ * ((Surv₂ j₂).card : ℝ) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ₂.2, one_mul]
      rw [h1, ← h2]
      exact Finset.sum_le_sum fun j₂ _ => mul_le_mul_of_nonneg_left (hslice j₂) (hμ₂.1 j₂)
    have hsurv_exp : ∑ j₂ : C₂, μ₂ j₂ * ((Surv₂ j₂).card : ℝ) ≤ (1 - β₂) * (KAB'.card : ℝ) := by
      have hexp_eq : (∑ j₂ : C₂, μ₂ j₂ * ((Surv₂ j₂).card : ℝ)) =
          ∑ k ∈ KAB', ∑ j₂ : C₂,
            μ₂ j₂ * (if (∀ i₂ : R₂, 0 < F.U k (Sum.inr i₂) → B i₂ j₂ ≠ 0) then (1 : ℝ) else 0) := by
        have hstep : ∀ j₂ : C₂, μ₂ j₂ * ((Surv₂ j₂).card : ℝ) =
            ∑ k ∈ KAB', μ₂ j₂ *
              (if (∀ i₂ : R₂, 0 < F.U k (Sum.inr i₂) → B i₂ j₂ ≠ 0) then (1 : ℝ) else 0) := by
          intro j₂
          have hc : ((Surv₂ j₂).card : ℝ) =
              ∑ k ∈ KAB', if (∀ i₂ : R₂, 0 < F.U k (Sum.inr i₂) → B i₂ j₂ ≠ 0) then (1 : ℝ) else 0 := by
            simp only [Surv₂, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          rw [hc, Finset.mul_sum]
        simp_rw [hstep]
        exact Finset.sum_comm
      rw [hexp_eq]
      have hterm : ∀ k ∈ KAB',
          (∑ j₂ : C₂, μ₂ j₂ *
            (if (∀ i₂ : R₂, 0 < F.U k (Sum.inr i₂) → B i₂ j₂ ≠ 0) then (1 : ℝ) else 0)) ≤ 1 - β₂ := by
        intro k hk
        simp only [KAB', Finset.mem_filter] at hk
        rcases hk.2.2.1 with ⟨i₂k, hi₂k⟩
        rcases hk.2.2.2 with ⟨⟨j₁k, j₂k⟩, hj₂k⟩
        have hBnz_k : ∃ j₂, B i₂k j₂ ≠ 0 := by
          refine ⟨j₂k, ne_of_gt ?_⟩
          have hdecB := F.decomp (Sum.inr i₂k) (j₁k, j₂k)
          simp only [oneProduct_inr] at hdecB
          rw [← hdecB]
          have hpos : 0 < F.U k (Sum.inr i₂k) * F.V k (j₁k, j₂k) := mul_pos hi₂k hj₂k
          exact lt_of_lt_of_le hpos (Finset.single_le_sum
            (fun t _ => mul_nonneg (F.U_nonneg t _) (F.V_nonneg t _)) (Finset.mem_univ k))
        have hrowk := hrow₂ i₂k hBnz_k
        have hsub : (∑ j₂ : C₂, μ₂ j₂ *
            (if (∀ i₂ : R₂, 0 < F.U k (Sum.inr i₂) → B i₂ j₂ ≠ 0) then (1 : ℝ) else 0)) ≤
            ∑ j₂ : C₂, μ₂ j₂ * (if B i₂k j₂ = 0 then (0 : ℝ) else 1) := by
          refine Finset.sum_le_sum fun j₂ _ => mul_le_mul_of_nonneg_left ?_ (hμ₂.1 j₂)
          split_ifs with hcond hzero
          · exact False.elim (hcond i₂k hi₂k hzero)
          · exact le_rfl
          · exact le_rfl
          · norm_num
        have hcomp : (∑ j₂ : C₂, μ₂ j₂ * (if B i₂k j₂ = 0 then (0 : ℝ) else 1)) =
            1 - rowZeroWeight B μ₂ i₂k := by
          have hadd : (∑ j₂ : C₂, μ₂ j₂ * (if B i₂k j₂ = 0 then (0 : ℝ) else 1)) +
              rowZeroWeight B μ₂ i₂k = 1 := by
            dsimp only [rowZeroWeight]
            rw [← Finset.sum_add_distrib]
            calc
              (∑ j₂ : C₂, (μ₂ j₂ * (if B i₂k j₂ = 0 then (0 : ℝ) else 1) +
                  if B i₂k j₂ = 0 then μ₂ j₂ else 0))
                = ∑ j₂ : C₂, μ₂ j₂ := Finset.sum_congr rfl fun j₂ _ => by
                    split_ifs <;> ring
              _ = 1 := hμ₂.2
          linarith
        linarith
      calc
        (∑ k ∈ KAB', ∑ j₂ : C₂, μ₂ j₂ *
            (if (∀ i₂ : R₂, 0 < F.U k (Sum.inr i₂) → B i₂ j₂ ≠ 0) then (1 : ℝ) else 0))
          ≤ ∑ _k ∈ KAB', (1 - β₂) := Finset.sum_le_sum hterm
        _ = (1 - β₂) * (KAB'.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  rcases Nat.eq_zero_or_pos KAB'.card with h0 | hpos
  · have hb0 := hbetaB 0 (zeroDensitySet_nonempty B)
    simpa [h0] using hb0
  · have hposR : (0 : ℝ) < (KAB'.card : ℝ) := Nat.cast_pos.mpr hpos
    have hsup : zeroDensity B ≤ ((KA'.card : ℝ) + (KAB'.card : ℝ) - (nonnegRank A : ℝ)) / (KAB'.card : ℝ) := by
      refine csSup_le ⟨0, zeroDensitySet_nonempty B⟩ fun β₂ hβ₂ => ?_
      have hbd := hbetaB β₂ hβ₂
      rw [le_div_iff₀ hposR]
      linarith
    rw [le_div_iff₀ hposR] at hsup
    linarith

theorem oneProduct_survival_bounds :
    ∀ {R₁ C₁ R₂ C₂ : Type*} [Fintype R₁] [Fintype R₂] [Fintype C₁] [Fintype C₂]
      [Nonempty C₁] [Nonempty C₂] (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ) {r : ℕ},
      NonnegFact (oneProduct A B) r →
      ∃ KA KB KAB : Finset (Fin r),
        Disjoint KA KB ∧ Disjoint KA KAB ∧ Disjoint KB KAB ∧
        KA.card + KB.card + KAB.card ≤ r ∧
        (nonnegRank A : ℝ) ≤ (KA.card : ℝ) + (1 - zeroDensity B) * (KAB.card : ℝ) ∧
        (nonnegRank B : ℝ) ≤ (KB.card : ℝ) + (1 - zeroDensity A) * (KAB.card : ℝ) := by
  intro R₁ C₁ R₂ C₂ _ _ _ _ _ _ A B r F
  classical
  let KA : Finset (Fin r) := Finset.univ.filter fun k =>
    (∃ i₁, 0 < F.U k (Sum.inl i₁)) ∧ ¬ (∃ i₂, 0 < F.U k (Sum.inr i₂)) ∧ (∃ c, 0 < F.V k c)
  let KB : Finset (Fin r) := Finset.univ.filter fun k =>
    ¬ (∃ i₁, 0 < F.U k (Sum.inl i₁)) ∧ (∃ i₂, 0 < F.U k (Sum.inr i₂)) ∧ (∃ c, 0 < F.V k c)
  let KAB : Finset (Fin r) := Finset.univ.filter fun k =>
    (∃ i₁, 0 < F.U k (Sum.inl i₁)) ∧ (∃ i₂, 0 < F.U k (Sum.inr i₂)) ∧ (∃ c, 0 < F.V k c)
  have hAB : Disjoint KA KB := Finset.disjoint_left.mpr fun k hkA hkB => by
    simp only [KA, KB, Finset.mem_filter] at hkA hkB
    exact hkB.2.1 hkA.2.1
  have hAAB : Disjoint KA KAB := Finset.disjoint_left.mpr fun k hkA hkAB => by
    simp only [KA, KAB, Finset.mem_filter] at hkA hkAB
    exact hkA.2.2.1 hkAB.2.2.1
  have hBAB : Disjoint KB KAB := Finset.disjoint_left.mpr fun k hkB hkAB => by
    simp only [KB, KAB, Finset.mem_filter] at hkB hkAB
    exact hkB.2.1 hkAB.2.1
  have hcard : KA.card + KB.card + KAB.card ≤ r := by
    rw [← Finset.card_union_of_disjoint hAB,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAAB, hBAB⟩)]
    simpa [Fintype.card_fin] using Finset.card_le_univ ((KA ∪ KB) ∪ KAB)
  have hleft := oneProduct_left_survival_bound A B F KA KAB rfl rfl
  let F_swap : NonnegFact (oneProduct B A) r :=
    { U := fun k => Sum.elim (fun r₂ => F.U k (Sum.inr r₂)) (fun r₁ => F.U k (Sum.inl r₁))
      V := fun k c => F.V k (c.2, c.1)
      U_nonneg := fun k i => by rcases i with r₂ | r₁ <;> exact F.U_nonneg k _
      V_nonneg := fun k c => F.V_nonneg k (c.2, c.1)
      decomp := fun i ⟨c₂, c₁⟩ => by
        rcases i with r₂ | r₁
        · simpa [oneProduct] using F.decomp (Sum.inr r₂) (c₁, c₂)
        · simpa [oneProduct] using F.decomp (Sum.inl r₁) (c₁, c₂) }
  let KB' : Finset (Fin r) := Finset.univ.filter fun k =>
    (∃ i₂, 0 < F_swap.U k (Sum.inl i₂)) ∧ ¬ (∃ i₁, 0 < F_swap.U k (Sum.inr i₁)) ∧ (∃ c, 0 < F_swap.V k c)
  let KAB' : Finset (Fin r) := Finset.univ.filter fun k =>
    (∃ i₂, 0 < F_swap.U k (Sum.inl i₂)) ∧ (∃ i₁, 0 < F_swap.U k (Sum.inr i₁)) ∧ (∃ c, 0 < F_swap.V k c)
  have hKB_eq : KB' = KB := by
    ext k
    simp_rw [KB', KB, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [F_swap, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨h2, h1, c, hc⟩; exact ⟨h1, h2, (c.2, c.1), hc⟩
    · rintro ⟨h1, h2, c, hc⟩; exact ⟨h2, h1, (c.2, c.1), hc⟩
  have hKAB_eq : KAB' = KAB := by
    ext k
    simp_rw [KAB', KAB, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [F_swap, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨h2, h1, c, hc⟩; exact ⟨h1, h2, (c.2, c.1), hc⟩
    · rintro ⟨h1, h2, c, hc⟩; exact ⟨h2, h1, (c.2, c.1), hc⟩
  have hright := oneProduct_left_survival_bound B A F_swap KB' KAB' rfl rfl
  rw [hKB_eq, hKAB_eq] at hright
  exact ⟨KA, KB, KAB, hAB, hAAB, hBAB, hcard, hleft, hright⟩

/-- Theorem B1(a): Exact `β`-additivity whenever `β(A) + β(B) ≥ 1`. -/
theorem theorem_B1a_beta_additivity :
    ∀ {R₁ C₁ R₂ C₂ : Type*} [Fintype R₁] [Fintype R₂] [Fintype C₁] [Fintype C₂]
      [Nonempty C₁] [Nonempty C₂] (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ),
      (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) →
      1 ≤ zeroDensity A + zeroDensity B →
      nonnegRank (oneProduct A B) = nonnegRank A + nonnegRank B := by
  intro R₁ C₁ R₂ C₂ _ _ _ _ _ _ A B hA hB hsum
  refine le_antisymm (nonnegRank_oneProduct_le A B hA hB) ?_
  obtain ⟨F⟩ := exists_nonnegFact_of_nonneg (oneProduct A B) (oneProduct_nonneg hA hB)
  rcases oneProduct_survival_bounds A B F with ⟨KA, KB, KAB, _, _, _, hcard, hleft, hright⟩
  have hcomb : (nonnegRank A : ℝ) + (nonnegRank B : ℝ) ≤
      (KA.card : ℝ) + (KB.card : ℝ) + (2 - zeroDensity A - zeroDensity B) * (KAB.card : ℝ) := by
    linarith
  have hcoeff : (2 - zeroDensity A - zeroDensity B) * (KAB.card : ℝ) ≤ (KAB.card : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (KAB.card : ℝ) from Nat.cast_nonneg _]
  have hreal : (nonnegRank A : ℝ) + (nonnegRank B : ℝ) ≤ (nonnegRank (oneProduct A B) : ℝ) := by
    have hcardR : (KA.card : ℝ) + (KB.card : ℝ) + (KAB.card : ℝ) ≤
        (nonnegRank (oneProduct A B) : ℝ) := by exact_mod_cast hcard
    linarith
  exact_mod_cast hreal

/-- Polytope specialization of Theorem B1(a): `β(P) + β(Q) ≥ 1 ⇒ xc(P × Q) = xc(P) + xc(Q)`. -/
theorem corollary_B1a_polytope_additivity :
    ∀ {d₁ I₁ V₁ d₂ I₂ V₂ : ℕ} (P : PolytopeRep d₁ I₁ V₁) (Q : PolytopeRep d₂ I₂ V₂),
      ((∃ v₁ v₂ : Fin V₁, P.vert v₁ ≠ P.vert v₂) ∨ (∀ i, ∃ v, slackMatrix P i v = 0)) →
      ((∃ w₁ w₂ : Fin V₂, Q.vert w₁ ≠ Q.vert w₂) ∨ (∀ i, ∃ w, slackMatrix Q i w = 0)) →
      1 ≤ zeroDensity (slackMatrix P) + zeroDensity (slackMatrix Q) →
      xc (P.prod Q) = xc P + xc Q := by
  intro d₁ I₁ V₁ d₂ I₂ V₂ P Q hP hQ hbeta
  have : Nonempty (Fin V₁) := ⟨⟨0, P.nonempty_V⟩⟩
  have : Nonempty (Fin V₂) := ⟨⟨0, Q.nonempty_V⟩⟩
  rw [xc_prod_eq_nonnegRank_oneProduct P Q hP hQ,
      yannakakis_xc_eq_nonnegRank P hP,
      yannakakis_xc_eq_nonnegRank Q hQ]
  exact theorem_B1a_beta_additivity (slackMatrix P) (slackMatrix Q)
    (slackMatrix_nonneg P) (slackMatrix_nonneg Q) hbeta

/-- Theorem B1(b): Parameterized subadditivity lower bounds for `β(A) + β(B) ≤ 1`.
  Note: Liu Section 7.3 Question 2 (universal infimum) remains open. -/
theorem theorem_B1b_parameterized_lb :
    ∀ {R₁ C₁ R₂ C₂ : Type*} [Fintype R₁] [Fintype R₂] [Fintype C₁] [Fintype C₂]
      [Nonempty C₁] [Nonempty C₂] (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ),
      (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) →
      (∃ i j, A i j ≠ 0) → (∃ i j, B i j ≠ 0) →
      zeroDensity A < 1 → zeroDensity B < 1 → zeroDensity A + zeroDensity B ≤ 1 →
      (nonnegRank A : ℝ) + (zeroDensity B / (1 - zeroDensity A)) * (nonnegRank B : ℝ) ≤
        (nonnegRank (oneProduct A B) : ℝ) ∧
      (zeroDensity A / (1 - zeroDensity B)) * (nonnegRank A : ℝ) + (nonnegRank B : ℝ) ≤
        (nonnegRank (oneProduct A B) : ℝ) ∧
      ((nonnegRank A : ℝ) + (nonnegRank B : ℝ)) / (2 - zeroDensity A - zeroDensity B) ≤
        (nonnegRank (oneProduct A B) : ℝ) := by
  intro R₁ C₁ R₂ C₂ _ _ _ _ _ _ A B hA hB hAnz hBnz hAlt hBlt hsum
  obtain ⟨F⟩ := exists_nonnegFact_of_nonneg (oneProduct A B) (oneProduct_nonneg hA hB)
  rcases oneProduct_survival_bounds A B F with ⟨KA, KB, KAB, _, _, _, hcard, hleft, hright⟩
  have hβA0 : 0 ≤ zeroDensity A := zeroDensity_nonneg A hAnz
  have hβB0 : 0 ≤ zeroDensity B := zeroDensity_nonneg B hBnz
  have h1A : 0 < 1 - zeroDensity A := sub_pos.mpr hAlt
  have h1B : 0 < 1 - zeroDensity B := sub_pos.mpr hBlt
  have hcardR : (KA.card : ℝ) + (KB.card : ℝ) + (KAB.card : ℝ) ≤
      (nonnegRank (oneProduct A B) : ℝ) := by exact_mod_cast hcard
  have hKA0 : (0 : ℝ) ≤ KA.card := Nat.cast_nonneg _
  have hKB0 : (0 : ℝ) ≤ KB.card := Nat.cast_nonneg _
  have hKAB0 : (0 : ℝ) ≤ KAB.card := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have hmul : (zeroDensity B / (1 - zeroDensity A)) * (nonnegRank B : ℝ) ≤
        (KB.card : ℝ) + zeroDensity B * (KAB.card : ℝ) := by
      have h1 : (zeroDensity B / (1 - zeroDensity A)) * (nonnegRank B : ℝ) ≤
          (zeroDensity B / (1 - zeroDensity A)) * ((KB.card : ℝ) + (1 - zeroDensity A) * (KAB.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hright (div_nonneg hβB0 h1A.le)
      have h2 : (zeroDensity B / (1 - zeroDensity A)) * ((KB.card : ℝ) + (1 - zeroDensity A) * (KAB.card : ℝ)) =
          (zeroDensity B / (1 - zeroDensity A)) * (KB.card : ℝ) + zeroDensity B * (KAB.card : ℝ) := by
        field_simp [h1A.ne']
      have h3 : zeroDensity B / (1 - zeroDensity A) ≤ 1 := by
        rw [div_le_one h1A]; linarith
      have h4 : (zeroDensity B / (1 - zeroDensity A)) * (KB.card : ℝ) ≤ (KB.card : ℝ) :=
        mul_le_of_le_one_left hKB0 h3
      linarith
    linarith
  · have hmul : (zeroDensity A / (1 - zeroDensity B)) * (nonnegRank A : ℝ) ≤
        (KA.card : ℝ) + zeroDensity A * (KAB.card : ℝ) := by
      have h1 : (zeroDensity A / (1 - zeroDensity B)) * (nonnegRank A : ℝ) ≤
          (zeroDensity A / (1 - zeroDensity B)) * ((KA.card : ℝ) + (1 - zeroDensity B) * (KAB.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hleft (div_nonneg hβA0 h1B.le)
      have h2 : (zeroDensity A / (1 - zeroDensity B)) * ((KA.card : ℝ) + (1 - zeroDensity B) * (KAB.card : ℝ)) =
          (zeroDensity A / (1 - zeroDensity B)) * (KA.card : ℝ) + zeroDensity A * (KAB.card : ℝ) := by
        field_simp [h1B.ne']
      have h3 : zeroDensity A / (1 - zeroDensity B) ≤ 1 := by
        rw [div_le_one h1B]; linarith
      have h4 : (zeroDensity A / (1 - zeroDensity B)) * (KA.card : ℝ) ≤ (KA.card : ℝ) :=
        mul_le_of_le_one_left hKA0 h3
      linarith
    linarith
  · have hden : 1 ≤ 2 - zeroDensity A - zeroDensity B := by linarith
    have hsum_rk : (nonnegRank A : ℝ) + (nonnegRank B : ℝ) ≤
        (2 - zeroDensity A - zeroDensity B) * (nonnegRank (oneProduct A B) : ℝ) := by
      have hcoeffA : (KA.card : ℝ) ≤ (2 - zeroDensity A - zeroDensity B) * (KA.card : ℝ) :=
        le_mul_of_one_le_left hKA0 hden
      have hcoeffB : (KB.card : ℝ) ≤ (2 - zeroDensity A - zeroDensity B) * (KB.card : ℝ) :=
        le_mul_of_one_le_left hKB0 hden
      have htot : (2 - zeroDensity A - zeroDensity B) *
          ((KA.card : ℝ) + (KB.card : ℝ) + (KAB.card : ℝ)) ≤
          (2 - zeroDensity A - zeroDensity B) * (nonnegRank (oneProduct A B) : ℝ) :=
        mul_le_mul_of_nonneg_left hcardR (by linarith)
      linarith
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 - zeroDensity A - zeroDensity B), mul_comm]
    exact hsum_rk

/-- Exact closure of zero-density under `oneProduct`: `β(A ⊗_1 B) = min(β(A), β(B))`. -/
theorem zeroDensity_oneProduct_eq_min :
    ∀ {R₁ C₁ R₂ C₂ : Type*} [Fintype C₁] [Fintype C₂] [Nonempty C₁] [Nonempty C₂]
      (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ),
      (∃ i₁ j₁, A i₁ j₁ ≠ 0) → (∃ i₂ j₂, B i₂ j₂ ≠ 0) →
      zeroDensity (oneProduct A B) = min (zeroDensity A) (zeroDensity B) := by
  intro R₁ C₁ R₂ C₂ _ _ _ _ A B hAnz hBnz
  rcases hAnz with ⟨i₁₀, j₁₀, hA0⟩
  rcases hBnz with ⟨i₂₀, j₂₀, hB0⟩
  have hABnz : ∃ i j, oneProduct A B i j ≠ 0 :=
    ⟨Sum.inl i₁₀, (j₁₀, j₂₀), by simpa using hA0⟩
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · refine csSup_le ⟨0, zeroDensitySet_nonempty (oneProduct A B)⟩ fun β ⟨π, hπ, hrow⟩ => ?_
      let μ₁ : C₁ → ℝ := fun j₁ => ∑ j₂ : C₂, π (j₁, j₂)
      have hμ₁ : IsProbDist μ₁ := ⟨fun j₁ => Finset.sum_nonneg fun j₂ _ => hπ.1 (j₁, j₂), by
        simpa [μ₁, Fintype.sum_prod_type] using hπ.2⟩
      refine le_zeroDensity_of_witness A μ₁ β ⟨i₁₀, j₁₀, hA0⟩ hμ₁ fun i₁ ⟨j₁, hi₁⟩ => ?_
      have h1 := hrow (Sum.inl i₁) ⟨(j₁, j₂₀), by simpa using hi₁⟩
      have heq : rowZeroWeight (oneProduct A B) π (Sum.inl i₁) = rowZeroWeight A μ₁ i₁ := by
        dsimp only [rowZeroWeight, μ₁]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        by_cases h0 : A i₁ c₁ = 0
        · simp [oneProduct_inl, h0]
        · simp [oneProduct_inl, h0]
      exact heq ▸ h1
    · refine csSup_le ⟨0, zeroDensitySet_nonempty (oneProduct A B)⟩ fun β ⟨π, hπ, hrow⟩ => ?_
      let μ₂ : C₂ → ℝ := fun j₂ => ∑ j₁ : C₁, π (j₁, j₂)
      have hμ₂ : IsProbDist μ₂ := ⟨fun j₂ => Finset.sum_nonneg fun j₁ _ => hπ.1 (j₁, j₂), by
        rw [Finset.sum_comm]
        simpa [μ₂, Fintype.sum_prod_type] using hπ.2⟩
      refine le_zeroDensity_of_witness B μ₂ β ⟨i₂₀, j₂₀, hB0⟩ hμ₂ fun i₂ ⟨j₂, hi₂⟩ => ?_
      have h2 := hrow (Sum.inr i₂) ⟨(j₁₀, j₂), by simpa using hi₂⟩
      have heq : rowZeroWeight (oneProduct A B) π (Sum.inr i₂) = rowZeroWeight B μ₂ i₂ := by
        dsimp only [rowZeroWeight, μ₂]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        by_cases h0 : B i₂ c₂ = 0
        · simp [oneProduct_inr, h0]
        · simp [oneProduct_inr, h0]
      exact heq ▸ h2
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hltA : zeroDensity A - ε < zeroDensity A := by linarith
    have hltB : zeroDensity B - ε < zeroDensity B := by linarith
    obtain ⟨β₁, ⟨μ₁, hμ₁, hrow₁⟩, hβ₁gt⟩ := exists_lt_of_lt_csSup ⟨0, zeroDensitySet_nonempty A⟩ hltA
    obtain ⟨β₂, ⟨μ₂, hμ₂, hrow₂⟩, hβ₂gt⟩ := exists_lt_of_lt_csSup ⟨0, zeroDensitySet_nonempty B⟩ hltB
    let π : C₁ × C₂ → ℝ := fun c => μ₁ c.1 * μ₂ c.2
    have hπ : IsProbDist π := ⟨fun c => mul_nonneg (hμ₁.1 c.1) (hμ₂.1 c.2), by
      dsimp only [π]
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hμ₁.2, hμ₂.2, mul_one]⟩
    have hrow_prod : ∀ i, (∃ c, oneProduct A B i c ≠ 0) →
        min β₁ β₂ ≤ rowZeroWeight (oneProduct A B) π i := by
      rintro (i₁ | i₂) ⟨⟨j₁, j₂⟩, hij⟩
      · have hw : rowZeroWeight (oneProduct A B) π (Sum.inl i₁) = rowZeroWeight A μ₁ i₁ := by
          dsimp only [rowZeroWeight, π]
          rw [Fintype.sum_prod_type]
          calc
            (∑ c₁ : C₁, ∑ c₂ : C₂, if A i₁ c₁ = 0 then μ₁ c₁ * μ₂ c₂ else 0)
              = ∑ c₁ : C₁, (if A i₁ c₁ = 0 then μ₁ c₁ else 0) * ∑ c₂ : C₂, μ₂ c₂ := by
                  refine Finset.sum_congr rfl fun c₁ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun c₂ _ => ?_
                  split_ifs <;> ring
            _ = ∑ c₁ : C₁, if A i₁ c₁ = 0 then μ₁ c₁ else 0 := by rw [hμ₂.2]; simp
        rw [hw]
        exact (min_le_left _ _).trans (hrow₁ i₁ ⟨j₁, by simpa using hij⟩)
      · have hw : rowZeroWeight (oneProduct A B) π (Sum.inr i₂) = rowZeroWeight B μ₂ i₂ := by
          dsimp only [rowZeroWeight, π]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          calc
            (∑ c₂ : C₂, ∑ c₁ : C₁, if B i₂ c₂ = 0 then μ₁ c₁ * μ₂ c₂ else 0)
              = ∑ c₂ : C₂, (if B i₂ c₂ = 0 then μ₂ c₂ else 0) * ∑ c₁ : C₁, μ₁ c₁ := by
                  refine Finset.sum_congr rfl fun c₂ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun c₁ _ => ?_
                  split_ifs <;> ring
            _ = ∑ c₂ : C₂, if B i₂ c₂ = 0 then μ₂ c₂ else 0 := by rw [hμ₁.2]; simp
        rw [hw]
        exact (min_le_right _ _).trans (hrow₂ i₂ ⟨j₂, by simpa using hij⟩)
    have hmem : min β₁ β₂ ≤ zeroDensity (oneProduct A B) :=
      le_zeroDensity_of_witness (oneProduct A B) π (min β₁ β₂) hABnz hπ hrow_prod
    have hmin_lt : min (zeroDensity A) (zeroDensity B) - ε ≤ min β₁ β₂ :=
      le_min (by linarith [min_le_left (zeroDensity A) (zeroDensity B)])
             (by linarith [min_le_right (zeroDensity A) (zeroDensity B)])
    linarith

end BetaAdditivityThm

/-! ## Section 3: Antipodal Covers, Hypersimplices, Catch #5, Bipyramids, Free Sums, & Liu `U_n^2` -/

section StructuralBetaClasses

/-- Antipodal facet-covering: any nonzero row misses at least one of `{j, ι j}` ⇒ `β ≥ 1/2`. -/
theorem antipodalFacetCovered_zeroDensity_ge_half :
    ∀ {R C : Type*} [Fintype C] [Nonempty C] (M : Matrix R C ℝ) (ι : C → C),
      (∃ i j, M i j ≠ 0) →
      (∀ i, (∃ j, M i j ≠ 0) → ∀ j, M i j = 0 ∨ M i (ι j) = 0) →
      (1 : ℝ) / 2 ≤ zeroDensity M := by
  intro R C _ _ M ι hnz hcov
  classical
  let j₀ : C := Classical.arbitrary C
  let μ : C → ℝ := fun j =>
    (if j = j₀ then (1 : ℝ) / 2 else 0) + (if j = ι j₀ then (1 : ℝ) / 2 else 0)
  have hμ : IsProbDist μ := ⟨fun j => by dsimp only [μ]; split_ifs <;> norm_num, by
    simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num⟩
  refine le_zeroDensity_of_witness M μ ((1 : ℝ) / 2) hnz hμ fun i hi => ?_
  dsimp only [rowZeroWeight, μ]
  have hsplit : (∑ j : C, if M i j = 0 then (if j = j₀ then (1 : ℝ) / 2 else 0) +
        (if j = ι j₀ then 1 / 2 else 0) else 0) =
      (if M i j₀ = 0 then (1 : ℝ) / 2 else 0) + (if M i (ι j₀) = 0 then 1 / 2 else 0) := by
    have h1 : ∀ j : C, (if M i j = 0 then (if j = j₀ then (1 : ℝ) / 2 else 0) +
          (if j = ι j₀ then (1 : ℝ) / 2 else 0) else 0) =
        (if j = j₀ then (if M i j = 0 then (1 : ℝ) / 2 else 0) else 0) +
        (if j = ι j₀ then (if M i j = 0 then (1 : ℝ) / 2 else 0) else 0) := fun j => by
      by_cases hm : M i j = 0 <;> by_cases hj1 : j = j₀ <;> by_cases hj2 : j = ι j₀ <;>
        simp_all
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  rw [hsplit]
  rcases hcov i hi j₀ with h0 | h1
  · simp [h0]
    split_ifs <;> norm_num
  · simp [h1]
    split_ifs <;> norm_num

/-- Facet-vertex slack matrix of the `d`-dimensional unit cube `[0,1]^d`. -/
def unitCubeSlack (d : ℕ) : Matrix (Fin d × Bool) (Fin d → Bool) ℝ :=
  fun ⟨r, b⟩ x => if x r = b then 0 else 1

theorem cube_zeroDensity_eq_half :
    ∀ d : ℕ, 1 ≤ d → zeroDensity (unitCubeSlack d) = 1 / 2 := by
  intro d hd
  have hnz : ∃ i j, unitCubeSlack d i j ≠ 0 :=
    ⟨(⟨0, hd⟩, true), (fun _ => false), by simp [unitCubeSlack]⟩
  refine le_antisymm ?_ ?_
  · let r₀ : Fin d := ⟨0, hd⟩
    let w : Fin d × Bool → ℝ := fun ⟨r, _⟩ => if r = r₀ then 1 / 2 else 0
    refine zeroDensity_le_of_dual (unitCubeSlack d) w (1 / 2)
      (fun ⟨r, _⟩ => by dsimp only [w]; split_ifs <;> norm_num) ?_ ?_ ?_
    · rw [Fintype.sum_prod_type]
      simp only [w, Fintype.sum_bool, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      norm_num
    · rintro ⟨r, b⟩ _
      refine ⟨fun _ => !b, ?_⟩
      cases b <;> simp [unitCubeSlack]
    · intro x
      rw [Fintype.sum_prod_type]
      have hsum : (∑ r : Fin d, ∑ b : Bool,
          if unitCubeSlack d (r, b) x = 0 then w (r, b) else 0) =
          ∑ b : Bool, if x r₀ = b then (1 : ℝ) / 2 else 0 := by
        have hterm : ∀ r : Fin d, (∑ b : Bool,
            if unitCubeSlack d (r, b) x = 0 then w (r, b) else 0) =
            if r = r₀ then (∑ b : Bool, if x r₀ = b then (1 : ℝ) / 2 else 0) else 0 := by
          intro r
          by_cases hr : r = r₀
          · subst hr; simp only [ite_true]; refine Finset.sum_congr rfl fun b _ => ?_
            cases hx : x r₀ <;> cases b <;> simp [unitCubeSlack, w, hx]
          · simp [hr, w, unitCubeSlack]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      cases x r₀ <;> simp
  · exact antipodalFacetCovered_zeroDensity_ge_half (unitCubeSlack d) (fun x r => !(x r)) hnz
      (fun ⟨r, b⟩ _ x => by cases hx : x r <;> cases b <;> simp [unitCubeSlack, hx])

/-- Facet-vertex slack matrix of the `d`-dimensional cross-polytope `◊_d`. -/
def crossPolytopeSlack (d : ℕ) : Matrix (Fin d → Bool) (Fin d × Bool) ℝ :=
  fun s ⟨r, b⟩ => if s r = b then 0 else 2

theorem crossPolytope_zeroDensity_eq_half :
    ∀ d : ℕ, 1 ≤ d → zeroDensity (crossPolytopeSlack d) = 1 / 2 := by
  intro d hd
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hnz : ∃ i j, crossPolytopeSlack d i j ≠ 0 :=
    ⟨(fun _ => false), (⟨0, hd⟩, true), by simp [crossPolytopeSlack]⟩
  refine le_antisymm ?_ ?_
  · let sF : Fin d → Bool := fun _ => false
    let sT : Fin d → Bool := fun _ => true
    have hne : sF ≠ sT := fun h => by
      have := congr_fun h ⟨0, hd⟩
      simp [sF, sT] at this
    let w : (Fin d → Bool) → ℝ := fun s =>
      (if s = sF then (1 : ℝ) / 2 else 0) + (if s = sT then 1 / 2 else 0)
    refine zeroDensity_le_of_dual (crossPolytopeSlack d) w (1 / 2)
      (fun s => by dsimp only [w]; split_ifs <;> norm_num) ?_ ?_ ?_
    · simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    · intro s _
      refine ⟨(⟨0, hd⟩, !(s ⟨0, hd⟩)), ?_⟩
      cases h : s ⟨0, hd⟩ <;> simp [crossPolytopeSlack, h]
    · rintro ⟨r, b⟩
      have hcol : ∀ s : Fin d → Bool,
          (if crossPolytopeSlack d s (r, b) = 0 then w s else 0) =
          (if s = sF then (if b = false then (1 : ℝ) / 2 else 0) else 0) +
          (if s = sT then (if b = true then (1 : ℝ) / 2 else 0) else 0) := by
        intro s
        by_cases h1 : s = sF
        · subst h1; cases b <;> simp [crossPolytopeSlack, w, hne, sF, sT]
        · by_cases h2 : s = sT
          · subst h2; cases b <;> simp [crossPolytopeSlack, w, hne.symm, sF, sT]
          · simp [w, h1, h2]
      simp_rw [hcol, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      cases b <;> norm_num
  · exact antipodalFacetCovered_zeroDensity_ge_half (crossPolytopeSlack d) (fun ⟨r, b⟩ => (r, !b)) hnz
      (fun s _ ⟨r, b⟩ => by cases hs : s r <;> cases b <;> simp [crossPolytopeSlack, hs])

/-- `k`-element vertex index type for the hypersimplex `Δ_{n, k}`. -/
abbrev HypersimplexVert (n k : ℕ) := { s : Finset (Fin n) // s.card = k }

/-- Box-inequality vertex slack matrix of the hypersimplex `Δ_{n, k}` (`(r, false)` = `x_r ≥ 0`, `(r, true)` = `1 - x_r ≥ 0`). -/
def hypersimplexSlack (n k : ℕ) : Matrix (Fin n × Bool) (HypersimplexVert n k) ℝ :=
  fun ⟨r, b⟩ s => if b then (if r ∈ s.1 then 0 else 1) else (if r ∈ s.1 then 1 else 0)

private lemma hypersimplexVert_nonempty {n k : ℕ} (hk : k ≤ n) : Nonempty (HypersimplexVert n k) := by
  have hcard : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨⟨s, hs⟩⟩

private lemma hypersimplex_count_mem (n k : ℕ) (r : Fin n) :
    (∑ s : HypersimplexVert n k, if r ∈ s.1 then (1 : ℝ) else 0) * (n : ℝ) =
      (k : ℝ) * (Fintype.card (HypersimplexVert n k) : ℝ) := by
  have hconst : ∀ r' : Fin n,
      (∑ s : HypersimplexVert n k, if r' ∈ s.1 then (1 : ℝ) else 0) =
      (∑ s : HypersimplexVert n k, if r ∈ s.1 then (1 : ℝ) else 0) := by
    intro r'
    let sw := Equiv.swap r r'
    let e : HypersimplexVert n k ≃ HypersimplexVert n k :=
      { toFun := fun s => ⟨s.1.map sw.toEmbedding, by simp [s.2]⟩
        invFun := fun s => ⟨s.1.map sw.toEmbedding, by simp [s.2]⟩
        left_inv := fun ⟨s, _⟩ => Subtype.ext (by ext x; simp [sw])
        right_inv := fun ⟨s, _⟩ => Subtype.ext (by ext x; simp [sw]) }
    refine Fintype.sum_equiv e _ _ fun s => ?_
    have hm : r' ∈ s.1 ↔ r ∈ (e s).1 := by
      change r' ∈ s.1 ↔ r ∈ s.1.map sw.toEmbedding
      rw [Finset.mem_map]
      constructor
      · intro hr'
        exact ⟨r', hr', by simp [sw]⟩
      · rintro ⟨a, ha, hsw⟩
        have h1 : a = r' := sw.injective (by simpa [sw] using hsw)
        exact h1 ▸ ha
    by_cases h1 : r' ∈ s.1
    · simp [h1, hm.mp h1]
    · simp [h1, mt hm.mpr h1]
  have htot : (∑ r' : Fin n, ∑ s : HypersimplexVert n k, if r' ∈ s.1 then (1 : ℝ) else 0) =
      (k : ℝ) * (Fintype.card (HypersimplexVert n k) : ℝ) := by
    rw [Finset.sum_comm]
    calc
      (∑ s : HypersimplexVert n k, ∑ r' : Fin n, if r' ∈ s.1 then (1 : ℝ) else 0)
        = ∑ s : HypersimplexVert n k, (s.1.card : ℝ) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp
      _ = ∑ _s : HypersimplexVert n k, (k : ℝ) := Finset.sum_congr rfl fun s _ => by rw [s.2]
      _ = (k : ℝ) * (Fintype.card (HypersimplexVert n k) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  calc
    (∑ s : HypersimplexVert n k, if r ∈ s.1 then (1 : ℝ) else 0) * (n : ℝ)
      = ∑ _r' : Fin n, (∑ s : HypersimplexVert n k, if r ∈ s.1 then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ = ∑ r' : Fin n, ∑ s : HypersimplexVert n k, if r' ∈ s.1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun r' _ => (hconst r').symm
    _ = (k : ℝ) * (Fintype.card (HypersimplexVert n k) : ℝ) := htot

theorem hypersimplex_zeroDensity_eq :
    ∀ n k : ℕ, 1 ≤ k → k < n →
      zeroDensity (hypersimplexSlack n k) = min (k : ℝ) ((n : ℝ) - k) / n := by
  intro n k hk1 hkn
  have : Nonempty (HypersimplexVert n k) := hypersimplexVert_nonempty hkn.le
  let s₀ : HypersimplexVert n k := Classical.arbitrary _
  have hs₀_pos : s₀.1.Nonempty := Finset.card_pos.mp (by rw [s₀.2]; omega)
  obtain ⟨r₀, hr₀⟩ := hs₀_pos
  have hnz : ∃ i j, hypersimplexSlack n k i j ≠ 0 :=
    ⟨(r₀, false), s₀, by simp [hypersimplexSlack, hr₀]⟩
  have hcard_pos : (0 : ℝ) < Fintype.card (HypersimplexVert n k) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine le_antisymm ?_ ?_
  · refine le_div_iff₀ hn_pos |>.mpr (le_min ?_ ?_)
    · refine (le_div_iff₀ hn_pos).mp (zeroDensity_le_of_dual (hypersimplexSlack n k)
        (fun ⟨_, b⟩ => if b then (1 : ℝ) / n else 0) ((k : ℝ) / n)
        (fun ⟨_, b⟩ => by cases b <;> positivity) ?_ ?_ ?_)
      · rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Fintype.card_fin, ne_of_gt hn_pos]
      · rintro ⟨r, b⟩ hb
        have hbT : b = true := by by_contra hf; cases b <;> simp at hb hf
        subst hbT
        have hne_s : ∃ s : HypersimplexVert n k, r ∉ s.1 := by
          let U := Finset.univ.erase r
          have hU : k ≤ U.card := by
            have : U.card = n - 1 := by simp [U, Finset.card_erase_of_mem]
            omega
          obtain ⟨s, hsU, hsc⟩ := Finset.exists_subset_card_eq hU
          refine ⟨⟨s, hsc⟩, fun hr => ?_⟩
          exact (Finset.notMem_erase r _) (hsU hr)
        obtain ⟨s, hs⟩ := hne_s
        exact ⟨s, by simp [hypersimplexSlack, hs]⟩
      · intro s
        rw [Fintype.sum_prod_type]
        have heq : (∑ r : Fin n, ∑ b : Bool, if hypersimplexSlack n k (r, b) s = 0
              then (if b then (1 : ℝ) / n else 0) else 0) = (k : ℝ) / n := by
          calc
            (∑ r : Fin n, ∑ b : Bool, if hypersimplexSlack n k (r, b) s = 0
                then (if b then (1 : ℝ) / n else 0) else 0)
              = ∑ r : Fin n, if r ∈ s.1 then (1 : ℝ) / n else 0 := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  by_cases hr : r ∈ s.1 <;> simp [hypersimplexSlack, hr]
            _ = (∑ r : Fin n, if r ∈ s.1 then (1 : ℝ) else 0) * (1 / n) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
            _ = (s.1.card : ℝ) / n := by
                  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
                    div_eq_mul_inv]
                  ring
            _ = (k : ℝ) / n := by rw [s.2]
        exact heq.le
    · refine (le_div_iff₀ hn_pos).mp (zeroDensity_le_of_dual (hypersimplexSlack n k)
        (fun ⟨_, b⟩ => if b then 0 else (1 : ℝ) / n) (((n : ℝ) - k) / n)
        (fun ⟨_, b⟩ => by cases b <;> positivity) ?_ ?_ ?_)
      · rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Fintype.card_fin, ne_of_gt hn_pos]
      · rintro ⟨r, b⟩ hb
        have hbF : b = false := by by_contra ht; cases b <;> simp at hb ht
        subst hbF
        have hmem_s : ∃ s : HypersimplexVert n k, r ∈ s.1 := by
          let U := Finset.univ.erase r
          have hU : k - 1 ≤ U.card := by
            have : U.card = n - 1 := by simp [U, Finset.card_erase_of_mem]
            omega
          obtain ⟨s', hs'U, hs'c⟩ := Finset.exists_subset_card_eq hU
          have hrns' : r ∉ s' := fun hr => (Finset.notMem_erase r _) (hs'U hr)
          refine ⟨⟨insert r s', by rw [Finset.card_insert_of_notMem hrns', hs'c]; omega⟩,
            Finset.mem_insert_self r s'⟩
        obtain ⟨s, hs⟩ := hmem_s
        exact ⟨s, by simp [hypersimplexSlack, hs]⟩
      · intro s
        rw [Fintype.sum_prod_type]
        have heq : (∑ r : Fin n, ∑ b : Bool, if hypersimplexSlack n k (r, b) s = 0
              then (if b then 0 else (1 : ℝ) / n) else 0) = ((n : ℝ) - k) / n := by
          calc
            (∑ r : Fin n, ∑ b : Bool, if hypersimplexSlack n k (r, b) s = 0
                then (if b then 0 else (1 : ℝ) / n) else 0)
              = ∑ r : Fin n, if r ∈ s.1 then 0 else (1 : ℝ) / n := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  by_cases hr : r ∈ s.1 <;> simp [hypersimplexSlack, hr]
            _ = ∑ r : Fin n, ((1 : ℝ) / n - (if r ∈ s.1 then (1 : ℝ) else 0) * (1 / n)) := by
                  refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
            _ = 1 - (s.1.card : ℝ) / n := by
                  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, mul_one_div, div_self hn_pos.ne', ← Finset.sum_mul,
                    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
                  ring
            _ = ((n : ℝ) - k) / n := by rw [s.2]; field_simp [hn_pos.ne']
        exact heq.le
  · let Ccard : ℝ := Fintype.card (HypersimplexVert n k)
    let μ : HypersimplexVert n k → ℝ := fun _ => 1 / Ccard
    have hμ : IsProbDist μ := ⟨fun _ => by positivity, by
      dsimp only [μ, Ccard]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hcard_pos.ne']⟩
    refine le_zeroDensity_of_witness (hypersimplexSlack n k) μ (min (k : ℝ) ((n : ℝ) - k) / n)
      hnz hμ fun ⟨r, b⟩ _ => ?_
    have hcnt := hypersimplex_count_mem n k r
    have hm : (∑ s : HypersimplexVert n k, if r ∈ s.1 then (1 : ℝ) else 0) / Ccard = (k : ℝ) / n := by
      dsimp only [Ccard]
      field_simp [hcard_pos.ne', hn_pos.ne']
      linarith
    have hnot : (∑ s : HypersimplexVert n k, if r ∉ s.1 then (1 : ℝ) else 0) / Ccard =
        ((n : ℝ) - k) / n := by
      have htot : (∑ s : HypersimplexVert n k, if r ∉ s.1 then (1 : ℝ) else 0) +
          (∑ s : HypersimplexVert n k, if r ∈ s.1 then (1 : ℝ) else 0) = Ccard := by
        rw [← Finset.sum_add_distrib]
        calc
          (∑ s : HypersimplexVert n k, ((if r ∉ s.1 then (1 : ℝ) else 0) +
              if r ∈ s.1 then 1 else 0))
            = ∑ _s : HypersimplexVert n k, (1 : ℝ) := Finset.sum_congr rfl fun s _ => by
                by_cases h : r ∈ s.1 <;> simp [h]
          _ = Ccard := by simp [Ccard]
      dsimp only [Ccard]
      dsimp only [Ccard] at htot
      field_simp [hcard_pos.ne', hn_pos.ne']
      nlinarith
    dsimp only [rowZeroWeight, μ]
    cases b
    · have hw : (∑ s : HypersimplexVert n k,
          if hypersimplexSlack n k (r, false) s = 0 then 1 / Ccard else 0) =
          (∑ s : HypersimplexVert n k, if r ∉ s.1 then (1 : ℝ) else 0) / Ccard := by
        rw [div_eq_mul_one_div (∑ s : HypersimplexVert n k, if r ∉ s.1 then (1 : ℝ) else 0), Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hr : r ∈ s.1 <;> simp [hypersimplexSlack, hr]
      rw [hw, hnot]
      exact div_le_div_of_nonneg_right (min_le_right _ _) hn_pos.le
    · have hw : (∑ s : HypersimplexVert n k,
          if hypersimplexSlack n k (r, true) s = 0 then 1 / Ccard else 0) =
          (∑ s : HypersimplexVert n k, if r ∈ s.1 then (1 : ℝ) else 0) / Ccard := by
        rw [div_eq_mul_one_div (∑ s : HypersimplexVert n k, if r ∈ s.1 then (1 : ℝ) else 0), Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hr : r ∈ s.1 <;> simp [hypersimplexSlack, hr]
      rw [hw, hm]
      exact div_le_div_of_nonneg_right (min_le_left _ _) hn_pos.le

theorem balanced_hypersimplex_zeroDensity_eq_half :
    ∀ k : ℕ, 1 ≤ k → zeroDensity (hypersimplexSlack (2 * k) k) = 1 / 2 := by
  intro k hk
  rw [hypersimplex_zeroDensity_eq (2 * k) k hk (by omega)]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2k : ((2 * k : ℕ) : ℝ) - (k : ℝ) = k := by push_cast; ring
  rw [h2k, min_self]
  push_cast
  field_simp [hk_pos.ne']

theorem hypersimplex_5_2_bounds :
    zeroDensity (hypersimplexSlack 5 2) = 2 / 5 ∧
    (nonnegRank (hypersimplexSlack 5 2) = 9 →
      15 ≤ nonnegRank (oneProduct (hypersimplexSlack 5 2) (hypersimplexSlack 5 2))) := by
  have hβ : zeroDensity (hypersimplexSlack 5 2) = 2 / 5 := by
    rw [hypersimplex_zeroDensity_eq 5 2 (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hβ, fun h9 => ?_⟩
  have : Nonempty (HypersimplexVert 5 2) := hypersimplexVert_nonempty (by norm_num)
  have hnn : ∀ i j, 0 ≤ hypersimplexSlack 5 2 i j := fun ⟨r, b⟩ s => by
    cases b <;> dsimp only [hypersimplexSlack] <;> split_ifs <;> norm_num
  have hnz : ∃ i j, hypersimplexSlack 5 2 i j ≠ 0 := by
    let s₀ : HypersimplexVert 5 2 := Classical.arbitrary _
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by rw [s₀.2]; norm_num)
    exact ⟨(r₀, false), s₀, by simp [hypersimplexSlack, hr₀]⟩
  have hlb := (theorem_B1b_parameterized_lb (hypersimplexSlack 5 2) (hypersimplexSlack 5 2)
    hnn hnn hnz hnz (by linarith) (by linarith) (by linarith)).1
  rw [hβ, h9] at hlb
  norm_num at hlb
  exact_mod_cast hlb

/-- Catch #5 counterexample: centrally symmetric regular hexagon has `β = 1/3 < 1/2`. -/
def regHexSlack : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => if j = i ∨ j.val = (i.val + 1) % 6 then 0 else 1

theorem regular_hexagon_zeroDensity_eq_third :
    zeroDensity regHexSlack = 1 / 3 ∧ zeroDensity regHexSlack < 1 / 2 := by
  have hnz : ∃ i j, regHexSlack i j ≠ 0 := ⟨0, 2, by simp [regHexSlack]⟩
  have hβ : zeroDensity regHexSlack = 1 / 3 := by
    refine le_antisymm ?_ ?_
    · refine zeroDensity_le_of_dual regHexSlack (fun _ => 1 / 6) (1 / 3)
        (fun _ => by norm_num) (by simp)
        (fun i _ => by fin_cases i <;> [exact ⟨2, by norm_num [regHexSlack]⟩;
          exact ⟨3, by norm_num [regHexSlack]⟩; exact ⟨4, by norm_num [regHexSlack]⟩;
          exact ⟨5, by norm_num [regHexSlack]⟩; exact ⟨0, by norm_num [regHexSlack]⟩;
          exact ⟨1, by norm_num [regHexSlack]⟩])
        (fun j => by fin_cases j <;> simp [Fin.sum_univ_six, regHexSlack] <;> norm_num)
    · refine le_zeroDensity_of_witness regHexSlack (fun _ => 1 / 6) (1 / 3) hnz
        ⟨fun _ => by norm_num, by simp⟩ fun i _ => ?_
      dsimp only [rowZeroWeight]
      fin_cases i <;> simp [Fin.sum_univ_six, regHexSlack] <;> norm_num
  exact ⟨hβ, by linarith⟩

/-- Fix #3: Any bipyramid whose facets each vanish on at least one of the two apices has `β ≥ 1/2`. -/
theorem bipyramid_zeroDensity_ge_half :
    ∀ {R C₀ : Type*} [Fintype C₀] (M : Matrix R (C₀ ⊕ Bool) ℝ),
      (∃ i j, M i j ≠ 0) →
      (∀ i, (∃ j, M i j ≠ 0) → M i (Sum.inr false) = 0 ∨ M i (Sum.inr true) = 0) →
      (1 : ℝ) / 2 ≤ zeroDensity M := by
  intro R C₀ _ M hnz hcov
  let μ : C₀ ⊕ Bool → ℝ := Sum.elim (fun _ => 0) (fun _ => 1 / 2)
  have hμ : IsProbDist μ := ⟨fun j => by rcases j with _ | _ <;> norm_num [μ], by
    rw [Fintype.sum_sum_type]; simp [μ]⟩
  refine le_zeroDensity_of_witness M μ ((1 : ℝ) / 2) hnz hμ fun i hi => ?_
  dsimp only [rowZeroWeight]
  rw [Fintype.sum_sum_type]
  have h0 : (∑ c₀ : C₀, if M i (Sum.inl c₀) = 0 then μ (Sum.inl c₀) else 0) = 0 :=
    Finset.sum_eq_zero fun c₀ _ => by split_ifs <;> simp [μ]
  rw [h0, zero_add, Fintype.sum_bool]
  rcases hcov i hi with hf | ht
  · simp [μ, hf]; split_ifs <;> norm_num
  · simp [μ, ht]; split_ifs <;> norm_num

/-- Triangular bipyramid `bipyr(Δ_2)`: equatorial `1/3` witnesses `β = 2/3 > 1/2`. -/
def triBipyrSlack : Matrix (Fin 3 × Bool) (Fin 3 ⊕ Bool) ℝ :=
  fun ⟨k, b⟩ v => match v with
  | Sum.inl e => if e = k then 1 else 0
  | Sum.inr s => if s = b then 0 else 1

theorem triangular_bipyramid_zeroDensity_eq_two_thirds :
    zeroDensity triBipyrSlack = 2 / 3 ∧ (1 : ℝ) / 2 < zeroDensity triBipyrSlack := by
  have hnz : ∃ i j, triBipyrSlack i j ≠ 0 := ⟨(0, false), Sum.inl 0, by norm_num [triBipyrSlack]⟩
  have hβ : zeroDensity triBipyrSlack = 2 / 3 := by
    refine le_antisymm ?_ ?_
    · refine zeroDensity_le_of_dual triBipyrSlack (fun _ => 1 / 6) (2 / 3)
        (fun _ => by norm_num)
        (by rw [Fintype.sum_prod_type, Fin.sum_univ_three]; simp; norm_num)
        (fun ⟨k, b⟩ _ => ⟨Sum.inl k, by simp [triBipyrSlack]⟩)
        (fun v => by
          rw [Fintype.sum_prod_type]
          rcases v with e | s
          · fin_cases e <;> simp [Fin.sum_univ_three, triBipyrSlack] <;> norm_num
          · cases s <;> simp [triBipyrSlack] <;> norm_num)
    · let μ : Fin 3 ⊕ Bool → ℝ := Sum.elim (fun _ => 1 / 3) (fun _ => 0)
      refine le_zeroDensity_of_witness triBipyrSlack μ (2 / 3) hnz
        ⟨fun v => by rcases v with e | s <;> norm_num [μ], by
          rw [Fintype.sum_sum_type]; simp [μ]⟩
        (fun ⟨k, b⟩ _ => by
          dsimp only [rowZeroWeight]
          rw [Fintype.sum_sum_type]
          fin_cases k <;> cases b <;>
            simp [Fin.sum_univ_three, triBipyrSlack, μ] <;> norm_num)
  exact ⟨hβ, by linarith⟩

/-- Dual free sum theorem (matrix and polytope forms): `xc(Q₁ ⊕ Q₂) = xc(Q₁) + xc(Q₂)` when `β ≥ 1/2`. -/
theorem dual_free_sum_matrix :
    ∀ {R₁ C₁ R₂ C₂ : Type*} [Fintype R₁] [Fintype R₂] [Fintype C₁] [Fintype C₂]
      [Nonempty C₁] [Nonempty C₂] (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ),
      (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) →
      1 ≤ zeroDensity A + zeroDensity B →
      nonnegRank (oneProduct A B)ᵀ = nonnegRank Aᵀ + nonnegRank Bᵀ := by
  intro R₁ C₁ R₂ C₂ _ _ _ _ _ _ A B hA hB hbeta
  simp only [nonnegRank_transpose]
  exact theorem_B1a_beta_additivity A B hA hB hbeta

theorem dual_free_sum_additivity :
    ∀ {d₁ I₁ V₁ d₂ I₂ V₂ dS IS VS : ℕ}
      (P₁ : PolytopeRep d₁ I₁ V₁) (P₂ : PolytopeRep d₂ I₂ V₂)
      (Q₁ : PolytopeRep d₁ V₁ I₁) (Q₂ : PolytopeRep d₂ V₂ I₂)
      (Q_sum : PolytopeRep dS IS VS)
      (e₁R : Fin V₁ ≃ Fin V₁) (e₁C : Fin I₁ ≃ Fin I₁)
      (e₂R : Fin V₂ ≃ Fin V₂) (e₂C : Fin I₂ ≃ Fin I₂)
      (eSR : Fin IS ≃ Fin V₁ × Fin V₂) (eSC : Fin VS ≃ Fin I₁ ⊕ Fin I₂),
      ((∃ w₁ w₂ : Fin I₁, Q₁.vert w₁ ≠ Q₁.vert w₂) ∨ (∀ i, ∃ v, slackMatrix Q₁ i v = 0)) →
      ((∃ w₁ w₂ : Fin I₂, Q₂.vert w₁ ≠ Q₂.vert w₂) ∨ (∀ i, ∃ v, slackMatrix Q₂ i v = 0)) →
      ((∃ w₁ w₂ : Fin VS, Q_sum.vert w₁ ≠ Q_sum.vert w₂) ∨ (∀ i, ∃ v, slackMatrix Q_sum i v = 0)) →
      slackMatrix Q₁ = (slackMatrix P₁)ᵀ.submatrix e₁R e₁C →
      slackMatrix Q₂ = (slackMatrix P₂)ᵀ.submatrix e₂R e₂C →
      slackMatrix Q_sum = (oneProduct (slackMatrix P₁) (slackMatrix P₂))ᵀ.submatrix eSR eSC →
      1 ≤ zeroDensity (slackMatrix P₁) + zeroDensity (slackMatrix P₂) →
      xc Q_sum = xc Q₁ + xc Q₂ := by
  intro d₁ I₁ V₁ d₂ I₂ V₂ dS IS VS P₁ P₂ Q₁ Q₂ Q_sum e₁R e₁C e₂R e₂C eSR eSC
    hQ₁ hQ₂ hQS hs₁ hs₂ hsS hbeta
  have : Nonempty (Fin V₁) := ⟨⟨0, P₁.nonempty_V⟩⟩
  have : Nonempty (Fin V₂) := ⟨⟨0, P₂.nonempty_V⟩⟩
  rw [yannakakis_xc_eq_nonnegRank Q_sum hQS, hsS, nonnegRank_equiv_congr,
      yannakakis_xc_eq_nonnegRank Q₁ hQ₁, hs₁, nonnegRank_equiv_congr,
      yannakakis_xc_eq_nonnegRank Q₂ hQ₂, hs₂, nonnegRank_equiv_congr]
  exact dual_free_sum_matrix (slackMatrix P₁) (slackMatrix P₂)
    (slackMatrix_nonneg P₁) (slackMatrix_nonneg P₂) hbeta

/-! ### Liu Section 6: `W_2(Λ)`, `M_{(2,n)}`, and Wedged `U_n^2` Self-Additivity -/

/-- The `6` unordered 2-subsets `T ∈ Finset (Fin 4)` of Liu's coarse bipartite graph `Γ_2`. -/
abbrev LiuR2 := { T : Finset (Fin 4) // T.card = 2 }

instance : Nonempty LiuR2 := ⟨⟨{0, 1}, by decide⟩⟩

/-- Coarse edges `(s, T)` with `s ∈ T` of `Γ_2`. -/
abbrev LiuE2 := { p : Fin 4 × LiuR2 // p.1 ∈ p.2.1 }

/-- Helper selecting the opposite endpoint of a 2-subset `T` containing `e.1.1`. -/
def liuOtherNode (e : LiuE2) : Fin 4 :=
  if 0 ∈ e.1.2.1 ∧ 0 ≠ e.1.1 then 0 else
  if 1 ∈ e.1.2.1 ∧ 1 ≠ e.1.1 then 1 else
  if 2 ∈ e.1.2.1 ∧ 2 ≠ e.1.1 then 2 else 3

/-- Canonical incident slot index `∈ Fin 3` for a left vertex `e.1.1`. -/
def liuEdgeLeftSlot (e : LiuE2) : Fin 3 :=
  let t := liuOtherNode e
  if h : t.val < e.1.1.val then ⟨t.val, by omega⟩ else ⟨t.val - 1, by omega⟩

/-- Canonical incident slot index `∈ Fin 2` for a right vertex `e.1.2`. -/
def liuEdgeRightSlot (e : LiuE2) : Fin 2 :=
  if e.1.1 ≤ liuOtherNode e then 0 else 1

/-- Rows of `W_2(Λ)`: expanded left (`Fin 3 → Fin N`) and right (`Fin 2 → Fin N`) vertices. -/
abbrev LiuW2Row (N : ℕ) := (Fin 4 × (Fin 3 → Fin N)) ⊕ (LiuR2 × (Fin 2 → Fin N))

/-- Columns of `W_2(Λ)`: small targets `(T, none)` and `Λ`-star shifts `(T, some (e, c))`. -/
abbrev LiuW2Col (N : ℕ) := LiuR2 × Option (LiuE2 × Fin N)

/-- Liu's Section 6.1 matrix `W_2(Λ)` over `N` copies per coarse edge and shift parameter `Λ`. -/
def liuW2Matrix (N : ℕ) (Λ : ℝ) : Matrix (LiuW2Row N) (LiuW2Col N) ℝ :=
  fun r c => match r with
  | Sum.inl (s, σ) =>
      (if s ∈ c.1.1 then (1 : ℝ) else 0) +
      (match c.2 with
      | none => 0
      | some (e, col) => if e.1.1 = s ∧ σ (liuEdgeLeftSlot e) = col then Λ else 0)
  | Sum.inr (T', σ) =>
      (if T' = c.1 then (1 : ℝ) else 0) +
      (match c.2 with
      | none => 0
      | some (e, col) => if e.1.2 = T' ∧ σ (liuEdgeRightSlot e) = col then Λ else 0)

lemma liuW2Matrix_nonneg (N : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∀ r c, 0 ≤ liuW2Matrix N Λ r c := by
  rintro (⟨s, σ⟩ | ⟨T', σ⟩) ⟨T, opt⟩ <;> dsimp only [liuW2Matrix]
  · rcases opt with _ | ⟨e, col⟩
    · split_ifs <;> norm_num
    · have h1 : (0 : ℝ) ≤ if s ∈ T.1 then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if e.1.1 = s ∧ σ (liuEdgeLeftSlot e) = col then Λ else 0 := by
        split_ifs <;> linarith
      linarith
  · rcases opt with _ | ⟨e, col⟩
    · split_ifs <;> norm_num
    · have h1 : (0 : ℝ) ≤ if T' = T then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if e.1.2 = T' ∧ σ (liuEdgeRightSlot e) = col then Λ else 0 := by
        split_ifs <;> linarith
      linarith

lemma liuW2Matrix_has_nonzero (N : ℕ) (hN : 1 ≤ N) (Λ : ℝ) :
    ∃ r c, liuW2Matrix N Λ r c ≠ 0 := by
  let T₀ : LiuR2 := ⟨{0, 1}, by decide⟩
  let σ₀ : Fin 3 → Fin N := fun _ => ⟨0, hN⟩
  refine ⟨Sum.inl (0, σ₀), (T₀, none), ?_⟩
  simp [liuW2Matrix, T₀]

private lemma liuW2_inl_pos {N : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (s : Fin 4) (σ : Fin 3 → Fin N) (T : LiuR2) (hs : s ∈ T.1) (opt : Option (LiuE2 × Fin N)) :
    0 < liuW2Matrix N Λ (Sum.inl (s, σ)) (T, opt) := by
  dsimp only [liuW2Matrix]
  have h1 : (if s ∈ T.1 then (1 : ℝ) else 0) = 1 := by simp [hs]
  rw [h1]
  cases opt with
  | none => norm_num
  | some p => dsimp only; split_ifs <;> linarith

theorem liuW2_zeroDensity_eq_half :
    ∀ (N : ℕ), 1 ≤ N → ∀ (Λ : ℝ), 0 ≤ Λ →
      zeroDensity (liuW2Matrix N Λ) = 1 / 2 := by
  intro N hN Λ hΛ
  classical
  have hcardR2 : Fintype.card LiuR2 = 6 := by decide
  have hmissL : ∀ s : Fin 4, (Finset.univ.filter (fun T : LiuR2 => s ∉ T.1)).card = 3 := by
    decide
  have hmissR : ∀ T : LiuR2, (Finset.univ.filter (fun s : Fin 4 => s ∉ T.1)).card = 2 := by
    decide
  have hhasT : ∀ s : Fin 4, ∃ T : LiuR2, s ∈ T.1 := by decide
  have hnz := liuW2Matrix_has_nonzero N hN Λ
  refine le_antisymm ?_ ?_
  · let σ₀ : Fin 3 → Fin N := fun _ => ⟨0, hN⟩
    let w : LiuW2Row N → ℝ := Sum.elim (fun p => if p.2 = σ₀ then 1 / 4 else 0) (fun _ => 0)
    refine zeroDensity_le_of_dual (liuW2Matrix N Λ) w (1 / 2)
      (fun r => by
        rcases r with ⟨s, σ⟩ | ⟨T', σ⟩
        · dsimp only [w, Sum.elim_inl]; split_ifs <;> norm_num
        · norm_num [w])
      ?_ ?_ ?_
    · rw [Fintype.sum_sum_type]
      have hR : (∑ p : LiuR2 × (Fin 2 → Fin N), w (Sum.inr p)) = 0 := by simp [w]
      rw [hR, add_zero, Fintype.sum_prod_type]
      calc
        (∑ _s : Fin 4, ∑ σ : Fin 3 → Fin N, if σ = σ₀ then (1 : ℝ) / 4 else 0)
          = ∑ _s : Fin 4, (1 : ℝ) / 4 := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              simp [Finset.sum_ite_eq']
        _ = 1 := by simp
    · rintro (⟨s, σ⟩ | ⟨T', σ⟩) hwpos
      · obtain ⟨T, hTs⟩ := hhasT s
        exact ⟨(T, none), by simp [liuW2Matrix, hTs]⟩
      · simp [w] at hwpos
    · rintro ⟨T, opt⟩
      rw [Fintype.sum_sum_type]
      have hR : (∑ p : LiuR2 × (Fin 2 → Fin N),
          if liuW2Matrix N Λ (Sum.inr p) (T, opt) = 0 then w (Sum.inr p) else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by split_ifs <;> simp [w]
      rw [hR, add_zero, Fintype.sum_prod_type]
      have hL : (∑ s : Fin 4, ∑ σ : Fin 3 → Fin N,
          if liuW2Matrix N Λ (Sum.inl (s, σ)) (T, opt) = 0 then w (Sum.inl (s, σ)) else 0) ≤
          ∑ s : Fin 4, if s ∉ T.1 then (1 : ℝ) / 4 else 0 := by
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases hs : s ∈ T.1
        · rw [show (if s ∉ T.1 then (1 : ℝ) / 4 else 0) = 0 by simp [hs]]
          refine Finset.sum_nonpos fun σ _ => ?_
          have hpos : liuW2Matrix N Λ (Sum.inl (s, σ)) (T, opt) ≠ 0 :=
            (liuW2_inl_pos hΛ s σ T hs opt).ne'
          simp [hpos]
        · rw [show (if s ∉ T.1 then (1 : ℝ) / 4 else 0) = 1 / 4 by simp [hs]]
          calc
            (∑ σ : Fin 3 → Fin N,
                if liuW2Matrix N Λ (Sum.inl (s, σ)) (T, opt) = 0 then w (Sum.inl (s, σ)) else 0)
              ≤ ∑ σ : Fin 3 → Fin N, if σ = σ₀ then (1 : ℝ) / 4 else 0 :=
                  Finset.sum_le_sum fun σ _ => by
                    dsimp only [w, Sum.elim_inl]
                    split_ifs <;> norm_num
            _ = 1 / 4 := by simp [Finset.sum_ite_eq']
      calc
        _ ≤ ∑ s : Fin 4, if s ∉ T.1 then (1 : ℝ) / 4 else 0 := hL
        _ = ((Finset.univ.filter (fun s : Fin 4 => s ∉ T.1)).card : ℝ) * (1 / 4) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = 1 / 2 := by rw [hmissR T]; norm_num
  · let μ : LiuW2Col N → ℝ := fun c => match c.2 with | none => 1 / 6 | some _ => 0
    have hμ0 : ∀ c, 0 ≤ μ c := fun ⟨T, opt⟩ => by cases opt <;> norm_num [μ]
    have hμ1 : ∑ c : LiuW2Col N, μ c = 1 := by
      rw [Fintype.sum_prod_type]
      calc
        (∑ T : LiuR2, ∑ opt : Option (LiuE2 × Fin N), μ (T, opt))
          = ∑ _T : LiuR2, (1 : ℝ) / 6 := by
              refine Finset.sum_congr rfl fun T _ => ?_
              rw [Fintype.sum_option]
              have hrest : (∑ x : LiuE2 × Fin N, μ (T, some x)) = 0 :=
                Finset.sum_eq_zero fun x _ => rfl
              rw [hrest, add_zero]
        _ = (Fintype.card LiuR2 : ℝ) * (1 / 6) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 1 := by rw [hcardR2]; norm_num
    refine le_zeroDensity_of_witness (liuW2Matrix N Λ) μ (1 / 2) hnz ⟨hμ0, hμ1⟩ fun r _ => ?_
    dsimp only [rowZeroWeight]
    rw [Fintype.sum_prod_type]
    have hsum_opt : ∀ T : LiuR2,
        (∑ opt : Option (LiuE2 × Fin N), if liuW2Matrix N Λ r (T, opt) = 0 then μ (T, opt) else 0) =
        if liuW2Matrix N Λ r (T, none) = 0 then 1 / 6 else 0 := fun T => by
      rw [Fintype.sum_option]
      have hrest : (∑ x : LiuE2 × Fin N,
          if liuW2Matrix N Λ r (T, some x) = 0 then μ (T, some x) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by split_ifs <;> rfl
      rw [hrest, add_zero]
    simp_rw [hsum_opt]
    rcases r with ⟨s, σ⟩ | ⟨T', σ⟩
    · have heq : (∑ T : LiuR2, if liuW2Matrix N Λ (Sum.inl (s, σ)) (T, none) = 0 then (1 : ℝ) / 6 else 0) =
          ((Finset.univ.filter (fun T : LiuR2 => s ∉ T.1)).card : ℝ) * (1 / 6) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 3; ext T; by_cases hs : s ∈ T.1 <;> simp [liuW2Matrix, hs]
      rw [heq, hmissL s]; norm_num
    · have heq : (∑ T : LiuR2, if liuW2Matrix N Λ (Sum.inr (T', σ)) (T, none) = 0 then (1 : ℝ) / 6 else 0) =
          ((Finset.univ.filter (fun T : LiuR2 => T ≠ T')).card : ℝ) * (1 / 6) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 3; ext T; by_cases hT : T' = T <;> simp [liuW2Matrix, hT, eq_comm]
      have hcardR : (Finset.univ.filter (fun T : LiuR2 => T ≠ T')).card = 5 := by
        have : (Finset.univ.filter (fun T : LiuR2 => T ≠ T')) = Finset.univ.erase T' := by
          ext T; simp [Finset.mem_erase, ne_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ T'), Finset.card_univ, hcardR2]
      rw [heq, hcardR]; norm_num

/-- Recursive `(n + 1)`-fold 1-product power `M^{\otimes_1 (n+1)}`. -/
abbrev IterRow (R : Type*) : ℕ → Type _
  | 0 => R
  | n + 1 => IterRow R n ⊕ R

abbrev IterCol (C : Type*) : ℕ → Type _
  | 0 => C
  | n + 1 => IterCol C n × C

instance instFintypeIterRow {R : Type*} [Fintype R] : ∀ n, Fintype (IterRow R n)
  | 0 => inferInstance
  | n + 1 => @instFintypeSum _ _ (instFintypeIterRow n) inferInstance

instance instFintypeIterCol {C : Type*} [Fintype C] : ∀ n, Fintype (IterCol C n)
  | 0 => inferInstance
  | n + 1 => @instFintypeProd _ _ (instFintypeIterCol n) inferInstance

instance instNonemptyIterCol {C : Type*} [Nonempty C] : ∀ n, Nonempty (IterCol C n)
  | 0 => inferInstance
  | n + 1 => @instNonemptyProd _ _ (instNonemptyIterCol n) inferInstance

def iterOneProduct {R C : Type*} (M : Matrix R C ℝ) :
    (n : ℕ) → Matrix (IterRow R n) (IterCol C n) ℝ
  | 0 => M
  | n + 1 => oneProduct (iterOneProduct M n) M

lemma iterOneProduct_nonneg {R C : Type*} (M : Matrix R C ℝ) (hM : ∀ i j, 0 ≤ M i j) :
    ∀ n i j, 0 ≤ iterOneProduct M n i j
  | 0 => hM
  | n + 1 => oneProduct_nonneg (iterOneProduct_nonneg M hM n) hM

lemma iterOneProduct_has_nonzero {R C : Type*} [Nonempty C] (M : Matrix R C ℝ)
    (hnz : ∃ i j, M i j ≠ 0) : ∀ n, ∃ i j, iterOneProduct M n i j ≠ 0
  | 0 => hnz
  | n + 1 =>
    let ⟨i, j, hij⟩ := iterOneProduct_has_nonzero M hnz n
    ⟨Sum.inl i, (j, Classical.arbitrary C), by simpa [iterOneProduct] using hij⟩

theorem zeroDensity_iterOneProduct :
    ∀ {R C : Type*} [Fintype C] [Nonempty C] (M : Matrix R C ℝ) (n : ℕ),
      (∃ i j, M i j ≠ 0) → zeroDensity (iterOneProduct M n) = zeroDensity M := by
  intro R C _ _ M n hnz
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [iterOneProduct]
    rw [zeroDensity_oneProduct_eq_min _ _ (iterOneProduct_has_nonzero M hnz n) hnz, ih, min_self]

/-- Liu's `M_{(2, n+1)} = W_2(Λ)^{⊗_1 (n+1)}` is self-additive under `oneProduct` (`β = 1/2`). -/
theorem liu_M2n_self_additive :
    ∀ (n N : ℕ), 1 ≤ N → ∀ (Λ : ℝ), 0 ≤ Λ →
      nonnegRank (oneProduct (iterOneProduct (liuW2Matrix N Λ) n)
                             (iterOneProduct (liuW2Matrix N Λ) n)) =
      2 * nonnegRank (iterOneProduct (liuW2Matrix N Λ) n) := by
  intro n N hN Λ hΛ
  have hβ : zeroDensity (iterOneProduct (liuW2Matrix N Λ) n) = 1 / 2 := by
    rw [zeroDensity_iterOneProduct (liuW2Matrix N Λ) n (liuW2Matrix_has_nonzero N hN Λ),
        liuW2_zeroDensity_eq_half N hN Λ hΛ]
  have hnn := iterOneProduct_nonneg (liuW2Matrix N Λ) (liuW2Matrix_nonneg N Λ hΛ) n
  have hadd := theorem_B1a_beta_additivity
    (iterOneProduct (liuW2Matrix N Λ) n) (iterOneProduct (liuW2Matrix N Λ) n)
    hnn hnn (by linarith)
  omega

/-- Liu Theorem 3 + `β = 1/2`: any Property (*) `k`-wedged lift `U_n` of `M_{(2,n+1)}` satisfies `rk_+((U_n)^2) = 2 * rk_+(U_n)`. -/
theorem liu_Un_wedged_self_additive :
    ∀ (n N k : ℕ), 1 ≤ N → ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ (σ : Fin k → IterCol (LiuW2Col N) n → ℝ),
      (∀ t c, 0 ≤ σ t c) → (∀ t, ∃ c, 0 < σ t c) →
      (∀ r, ∃ c, iterOneProduct (liuW2Matrix N Λ) n r c = 0) →
      (∀ t r, ∃ c, iterOneProduct (liuW2Matrix N Λ) n r c = 0 ∧ 0 < σ t c) →
      nonnegRank (oneProduct (iterWedgeMatrix (iterOneProduct (liuW2Matrix N Λ) n) σ)
                             (iterWedgeMatrix (iterOneProduct (liuW2Matrix N Λ) n) σ)) =
      2 * nonnegRank (iterWedgeMatrix (iterOneProduct (liuW2Matrix N Λ) n) σ) := by
  intro n N k hN Λ hΛ σ hσ hσ_pos htight hstar
  let M := iterOneProduct (liuW2Matrix N Λ) n
  have hM := iterOneProduct_nonneg (liuW2Matrix N Λ) (liuW2Matrix_nonneg N Λ hΛ) n
  rw [rk_plus_oneProduct_iterWedgeMatrix_eq M M σ σ hM hM hσ hσ hσ_pos hσ_pos htight htight hstar hstar,
      rk_plus_iterWedgeMatrix_eq k M σ hM hσ hσ_pos hstar]
  have hM2 := liu_M2n_self_additive n N hN Λ hΛ
  change nonnegRank (oneProduct M M) = 2 * nonnegRank M at hM2
  rw [hM2]
  omega

end StructuralBetaClasses

