import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Phase 6 Sprint 10 (Module 1): Nonnegative Rank, 1-Products, Geometric Yannakakis,
  Wedge Transfer, and Zero-Density `β`-Additivity

## [PRIMARY_SOURCE_ANCHOR]
- **`arXiv:2611.33631v2` (Minhao Liu, 2026-11-27, *Unbounded savings in the extension complexity
  of Cartesian products*):**
  - Repository commit: `chineseschrodingercat/product-extension-complexity@99a059b98d06e1b912bb033b56314121024c9040`.
  - **Theorem 3** (*Transfer by facet wedges*): $\mathrm{xc}(\widehat{Q}) = \mathrm{rk}_+ M + 2k$ and
    $\mathrm{xc}(\widehat{Q} \times \widehat{Q}') = \mathrm{rk}_+(M \otimes_1 M') + 2k + 2k'$.
  - **Section 6 (`§6.1`):** Coarse bipartite graph $\Gamma_2$, $N=6$, small targets $v_T$ ($T \in \binom{[4]}{2}$),
    star shifts $\Lambda g_{(e,c)}$, $W_2(\Lambda)$, and $M_{(2,n)} = W_2(\Lambda)^{[n]}$ lifting to $U_n$.
  - **Section 7.3 (*Open questions*, Q2 & Q3):** *"Does additivity hold for 0/1 polytopes, or for
    matroid base polytopes under direct sum?"* and infimum $\mathrm{xc}(U \times V) / (\mathrm{xc}(U) + \mathrm{xc}(V))$.

## Module 1 Scope (`Phase6Mathlib.ZeroOneXC`)
1. Nonnegative factorization (`NonnegFact`, `nonnegRank`), `oneProduct`, monotonicity, `Equiv` invariance,
   and transpose invariance (`nonnegRank_transpose`).
2. Elementary Farkas lemma (`fourier_motzkin_farkas`), affine Farkas (`affine_farkas_system`), and
   conic-one decomposition (`affine_farkas_const_one`).
3. Polytope representation (`PolytopeRep d I V`), extended formulation (`ExtendedFormulation`, `xc`),
   and BOTH directions of true geometric Yannakakis (`yannakakis_xc_eq_nonnegRank`,
   `xc_prod_eq_nonnegRank_oneProduct`).
4. Bottom-up `wedgeMatrix` and `iterWedgeMatrix` Property (*) induction (`rk_plus_wedgeMatrix_eq`,
   `rk_plus_iterWedgeMatrix_eq`), product commutativity, and unconditional `xc (P × [0,1]) = xc P + 2`.
5. Part B zero-density `β`-additivity (`theorem_B1a_beta_additivity`, `theorem_B1b_parameterized_lb`),
   `zeroDensity_oneProduct_eq_min`, antipodal facet-covers (`[0,1]^d`, `◊_d`, `Δ_{2k,k}`), bipyramids,
   dual free sums, Liu's `M_{(2,n)}` / `U_n` self-additivity, and `Δ_{5,2}` parameterized lower bound.
-/

namespace Phase6Mathlib.ZeroOneXC

open Finset Matrix

/-! ## Section 1: Nonnegative Rank & 1-Product Framework -/

section NonnegRank

/-- A rank-`r` nonnegative factorization of a matrix `M : Matrix R C ℝ`. -/
structure NonnegFact {R C : Type*} (M : Matrix R C ℝ) (r : ℕ) where
  U : Fin r → R → ℝ
  V : Fin r → C → ℝ
  U_nonneg : ∀ k i, 0 ≤ U k i
  V_nonneg : ∀ k j, 0 ≤ V k j
  decomp : ∀ i j, ∑ k : Fin r, U k i * V k j = M i j

/-- Nonnegative rank of `M : Matrix R C ℝ` as `sInf` of feasible nonnegative factorization ranks. -/
noncomputable def nonnegRank {R C : Type*} (M : Matrix R C ℝ) : ℕ :=
  sInf {r : ℕ | Nonempty (NonnegFact M r)}

/-- Every entrywise-nonnegative matrix with finite rows admits a trivial factorization of rank `card R`. -/
theorem nonnegFact_of_nonneg :
    ∀ {R C : Type*} [Fintype R] [DecidableEq R] (M : Matrix R C ℝ),
      (∀ i j, 0 ≤ M i j) → Nonempty (NonnegFact M (Fintype.card R)) := by
  intro R C _ _ M hM
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  refine ⟨⟨fun k i => if e i = k then 1 else 0, fun k j => M (e.symm k) j, ?_, ?_, ?_⟩⟩
  · intro k i; split_ifs <;> norm_num
  · intro k j; exact hM (e.symm k) j
  · intro i j
    have hsum : (∑ k : Fin (Fintype.card R), (if e i = k then (1 : ℝ) else 0) * M (e.symm k) j) =
        ∑ k : Fin (Fintype.card R), if k = e i then M (e.symm k) j else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hi : e i = k
      · simp [hi]
      · have hne : k ≠ e i := Ne.symm hi
        simp [hi, hne]
    rw [hsum, Finset.sum_ite_eq']
    simp

theorem nonnegRank_le_of_fact :
    ∀ {R C : Type*} {M : Matrix R C ℝ} {r : ℕ},
      NonnegFact M r → nonnegRank M ≤ r := by
  intro R C M r F
  exact Nat.sInf_le ⟨F⟩

theorem exists_nonnegFact_of_nonneg :
    ∀ {R C : Type*} [Fintype R] (M : Matrix R C ℝ),
      (∀ i j, 0 ≤ M i j) → Nonempty (NonnegFact M (nonnegRank M)) := by
  intro R C _ M hM
  classical
  have hne : {r : ℕ | Nonempty (NonnegFact M r)}.Nonempty :=
    ⟨Fintype.card R, nonnegFact_of_nonneg M hM⟩
  exact Nat.sInf_mem hne

theorem le_nonnegRank_of_forall :
    ∀ {R C : Type*} [Fintype R] (M : Matrix R C ℝ) (n : ℕ),
      (∀ i j, 0 ≤ M i j) → (∀ r, Nonempty (NonnegFact M r) → n ≤ r) → n ≤ nonnegRank M := by
  intro R C _ M n hM hfor
  obtain ⟨F⟩ := exists_nonnegFact_of_nonneg M hM
  exact hfor (nonnegRank M) ⟨F⟩

/-- Restricting a factorization to a Finset `S` of indices gives a smaller factorization. -/
noncomputable def NonnegFact.restrict {R C : Type*} {M : Matrix R C ℝ} {r : ℕ}
    (F : NonnegFact M r) (S : Finset (Fin r))
    (hS : ∀ i j, ∑ k ∈ S, F.U k i * F.V k j = M i j) : NonnegFact M S.card where
  U k := F.U ((S.equivFin.symm k : {x : Fin r // x ∈ S}) : Fin r)
  V k := F.V ((S.equivFin.symm k : {x : Fin r // x ∈ S}) : Fin r)
  U_nonneg k i := F.U_nonneg _ i
  V_nonneg k j := F.V_nonneg _ j
  decomp i j := by
    let e := S.equivFin
    rw [← hS i j]
    have hs : (∑ k ∈ (Finset.univ : Finset (Fin S.card)),
          F.U ((e.symm k : {x : Fin r // x ∈ S}) : Fin r) i *
          F.V ((e.symm k : {x : Fin r // x ∈ S}) : Fin r) j) =
        ∑ x ∈ S, F.U x i * F.V x j := by
      refine Finset.sum_bij (fun k _ => ((e.symm k : {x : Fin r // x ∈ S}) : Fin r))
        (fun k _ => (e.symm k).2)
        (fun k₁ _ k₂ _ h => e.symm.injective (Subtype.ext h))
        (fun x hx => ⟨e ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
        (fun k _ => rfl)
    exact hs

/-- Every minimal-rank nonnegative factorization of a finite nonnegative matrix has nonzero rank-1 terms. -/
theorem exists_minimal_nonnegFact :
    ∀ {R C : Type*} [Fintype R] (M : Matrix R C ℝ),
      (∀ i j, 0 ≤ M i j) →
      ∃ F : NonnegFact M (nonnegRank M),
        ∀ k : Fin (nonnegRank M), (∃ i, 0 < F.U k i) ∧ (∃ j, 0 < F.V k j) := by
  intro R C _ M hM
  obtain ⟨F⟩ := exists_nonnegFact_of_nonneg M hM
  refine ⟨F, fun k => ?_⟩
  constructor
  · by_contra hno
    push Not at hno
    have hU0 : ∀ i, F.U k i = 0 := fun i => le_antisymm (hno i) (F.U_nonneg k i)
    let S := (Finset.univ : Finset (Fin (nonnegRank M))).erase k
    have hS : ∀ i j, ∑ t ∈ S, F.U t i * F.V t j = M i j := by
      intro i j
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (nonnegRank M)))
        (fun t => F.U t i * F.V t j) (Finset.mem_univ k)
      rw [hU0 i, zero_mul, zero_add] at hadd
      rw [hadd, F.decomp]
    have hle := nonnegRank_le_of_fact (F.restrict S hS)
    have hcard : S.card < nonnegRank M := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_lt (Nat.pos_of_ne_zero (fun hz => by rw [hz] at k; exact Fin.elim0 k)) Nat.one_pos
    omega
  · by_contra hno
    push Not at hno
    have hV0 : ∀ j, F.V k j = 0 := fun j => le_antisymm (hno j) (F.V_nonneg k j)
    let S := (Finset.univ : Finset (Fin (nonnegRank M))).erase k
    have hS : ∀ i j, ∑ t ∈ S, F.U t i * F.V t j = M i j := by
      intro i j
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (nonnegRank M)))
        (fun t => F.U t i * F.V t j) (Finset.mem_univ k)
      rw [hV0 j, mul_zero, zero_add] at hadd
      rw [hadd, F.decomp]
    have hle := nonnegRank_le_of_fact (F.restrict S hS)
    have hcard : S.card < nonnegRank M := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_lt (Nat.pos_of_ne_zero (fun hz => by rw [hz] at k; exact Fin.elim0 k)) Nat.one_pos
    omega

/-- The 1-product `A ⊗_1 B` of two matrices `A` and `B`. -/
def oneProduct {R₁ C₁ R₂ C₂ : Type*}
    (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ) : Matrix (R₁ ⊕ R₂) (C₁ × C₂) ℝ :=
  Sum.elim (fun r₁ c => A r₁ c.1) (fun r₂ c => B r₂ c.2)

@[simp] lemma oneProduct_inl {R₁ C₁ R₂ C₂ : Type*}
    (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ) (r₁ : R₁) (c₁ : C₁) (c₂ : C₂) :
    oneProduct A B (Sum.inl r₁) (c₁, c₂) = A r₁ c₁ := rfl

@[simp] lemma oneProduct_inr {R₁ C₁ R₂ C₂ : Type*}
    (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ) (r₂ : R₂) (c₁ : C₁) (c₂ : C₂) :
    oneProduct A B (Sum.inr r₂) (c₁, c₂) = B r₂ c₂ := rfl

lemma oneProduct_nonneg {R₁ C₁ R₂ C₂ : Type*}
    {A : Matrix R₁ C₁ ℝ} {B : Matrix R₂ C₂ ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ oneProduct A B i j := by
  rintro (r₁ | r₂) ⟨c₁, c₂⟩
  · exact hA r₁ c₁
  · exact hB r₂ c₂

/-- Subadditivity of nonnegative rank under 1-product: `rk_+(A ⊗_1 B) ≤ rk_+(A) + rk_+(B)`. -/
theorem nonnegRank_oneProduct_le :
    ∀ {R₁ C₁ R₂ C₂ : Type*} [Fintype R₁] [Fintype R₂]
      (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ),
      (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) →
      nonnegRank (oneProduct A B) ≤ nonnegRank A + nonnegRank B := by
  intro R₁ C₁ R₂ C₂ _ _ A B hA hB
  obtain ⟨FA⟩ := exists_nonnegFact_of_nonneg A hA
  obtain ⟨FB⟩ := exists_nonnegFact_of_nonneg B hB
  let e : Fin (nonnegRank A + nonnegRank B) ≃ Fin (nonnegRank A) ⊕ Fin (nonnegRank B) :=
    finSumFinEquiv.symm
  refine nonnegRank_le_of_fact ⟨
    fun k => Sum.elim (fun r₁ => (e k).elim (fun ka => FA.U ka r₁) (fun _ => 0))
                      (fun r₂ => (e k).elim (fun _ => 0) (fun kb => FB.U kb r₂)),
    fun k c => (e k).elim (fun ka => FA.V ka c.1) (fun kb => FB.V kb c.2),
    ?_, ?_, ?_⟩
  · intro k i
    rcases i with r₁ | r₂ <;> cases e k with
    | inl ka => simp [FA.U_nonneg]
    | inr kb => simp [FB.U_nonneg]
  · intro k c
    cases e k with
    | inl ka => exact FA.V_nonneg ka c.1
    | inr kb => exact FB.V_nonneg kb c.2
  · intro i ⟨c₁, c₂⟩
    have hsum := Fintype.sum_equiv e _ (fun s : Fin (nonnegRank A) ⊕ Fin (nonnegRank B) =>
      (i.elim (fun r₁ => s.elim (fun ka => FA.U ka r₁) (fun _ => 0))
              (fun r₂ => s.elim (fun _ => 0) (fun kb => FB.U kb r₂))) *
      (s.elim (fun ka => FA.V ka c₁) (fun kb => FB.V kb c₂))) (fun _ => rfl)
    rw [hsum, Fintype.sum_sum_type]
    rcases i with r₁ | r₂
    · simp [FA.decomp]
    · simp [FB.decomp]

theorem nonnegRank_mono_submatrix :
    ∀ {R₁ C₁ R₂ C₂ : Type*} [Fintype R₁]
      (A : Matrix R₁ C₁ ℝ), (∀ i j, 0 ≤ A i j) → ∀ (f : R₂ → R₁) (g : C₂ → C₁),
      nonnegRank (A.submatrix f g) ≤ nonnegRank A := by
  intro R₁ C₁ R₂ C₂ _ A hA f g
  obtain ⟨F⟩ := exists_nonnegFact_of_nonneg A hA
  exact nonnegRank_le_of_fact ⟨fun k i => F.U k (f i), fun k j => F.V k (g j),
    fun k i => F.U_nonneg k (f i), fun k j => F.V_nonneg k (g j),
    fun i j => F.decomp (f i) (g j)⟩

theorem nonnegRank_mono_col_submatrix :
    ∀ {R C₁ C₂ : Type*} [Fintype R]
      (A : Matrix R C₁ ℝ), (∀ i j, 0 ≤ A i j) → ∀ (g : C₂ → C₁),
      nonnegRank (A.submatrix id g) ≤ nonnegRank A := by
  intro R C₁ C₂ _ A hA g
  exact nonnegRank_mono_submatrix A hA id g

theorem nonnegRank_equiv_congr :
    ∀ {R₁ C₁ R₂ C₂ : Type*} (A : Matrix R₁ C₁ ℝ) (eR : R₂ ≃ R₁) (eC : C₂ ≃ C₁),
      nonnegRank (A.submatrix eR eC) = nonnegRank A := by
  intro R₁ C₁ R₂ C₂ A eR eC
  have hset : {r : ℕ | Nonempty (NonnegFact (A.submatrix eR eC) r)} =
      {r : ℕ | Nonempty (NonnegFact A r)} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨F⟩
      exact ⟨⟨fun k i => F.U k (eR.symm i), fun k j => F.V k (eC.symm j),
        fun k i => F.U_nonneg k _, fun k j => F.V_nonneg k _,
        fun i j => by simpa using F.decomp (eR.symm i) (eC.symm j)⟩⟩
    · rintro ⟨F⟩
      exact ⟨⟨fun k i => F.U k (eR i), fun k j => F.V k (eC j),
        fun k i => F.U_nonneg k _, fun k j => F.V_nonneg k _,
        fun i j => F.decomp (eR i) (eC j)⟩⟩
  simp [nonnegRank, hset]

theorem nonnegRank_transpose :
    ∀ {R C : Type*} (A : Matrix R C ℝ),
      nonnegRank Aᵀ = nonnegRank A := by
  intro R C A
  have hset : {r : ℕ | Nonempty (NonnegFact Aᵀ r)} =
      {r : ℕ | Nonempty (NonnegFact A r)} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨F⟩
      exact ⟨⟨F.V, F.U, F.V_nonneg, F.U_nonneg,
        fun i j => by simpa [mul_comm] using F.decomp j i⟩⟩
    · rintro ⟨F⟩
      exact ⟨⟨F.V, F.U, F.V_nonneg, F.U_nonneg,
        fun i j => by simpa [mul_comm] using F.decomp j i⟩⟩
  simp [nonnegRank, hset]

end NonnegRank

/-! ## Section 2: Elementary Farkas & Affine Farkas over `ℝ` -/

section Farkas

/-- Elementary homogeneous Farkas lemma over `ℝ` proved by induction on row count `m`. -/
theorem fourier_motzkin_farkas :
    ∀ {m n : ℕ} (M : Fin m → Fin n → ℝ) (c : Fin n → ℝ),
      (∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * M i j = c j)) ∨
      (∃ x : Fin n → ℝ, (∀ i, 0 ≤ ∑ j, M i j * x j) ∧ ∑ j, c j * x j < 0) := by
  intro m
  induction m with
  | zero =>
    intro n M c
    by_cases hc : c = 0
    · left
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun j => by simp [hc]⟩
    · right
      refine ⟨fun j => -c j, fun i => Fin.elim0 i, ?_⟩
      have hne : ∃ j₀ : Fin n, c j₀ ≠ 0 := by
        by_contra h0; push Not at h0; exact hc (funext h0)
      obtain ⟨j₀, hj₀⟩ := hne
      have hpos : 0 < ∑ j : Fin n, c j * c j := by
        have hle : c j₀ * c j₀ ≤ ∑ j : Fin n, c j * c j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (c j)) (Finset.mem_univ j₀)
        exact lt_of_lt_of_le (mul_self_pos.mpr hj₀) hle
      have hsum : (∑ j : Fin n, c j * (-c j)) = -∑ j : Fin n, c j * c j := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
      linarith
  | succ m ih =>
    intro n M c
    let a : Fin n → ℝ := M 0
    let M' : Fin m → Fin n → ℝ := fun i => M i.succ
    rcases ih M' c with ⟨y', hy', hsum'⟩ | ⟨x₀, hx₀, hcx₀⟩
    · left
      refine ⟨Fin.cons 0 y', Fin.cases (le_refl 0) hy', fun j => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
      exact hsum' j
    · by_cases ha : 0 ≤ ∑ j, a j * x₀ j
      · right
        exact ⟨x₀, Fin.cases ha hx₀, hcx₀⟩
      · have hd_neg : ∑ j, a j * x₀ j < 0 := lt_of_not_ge ha
        let d : ℝ := ∑ j, a j * x₀ j
        have hd_ne : d ≠ 0 := ne_of_lt hd_neg
        let β : Fin m → ℝ := fun i => -(∑ j, M' i j * x₀ j) / d
        let α : ℝ := (∑ j, c j * x₀ j) / d
        have hβ_nonneg : ∀ i, 0 ≤ β i := fun i =>
          div_nonneg_of_nonpos (neg_nonpos.mpr (hx₀ i)) (le_of_lt hd_neg)
        have hα_pos : 0 < α := div_pos_of_neg_of_neg hcx₀ hd_neg
        let N : Fin m → Fin n → ℝ := fun i j => M' i j + β i * a j
        let c' : Fin n → ℝ := fun j => c j - α * a j
        have hNx₀ : ∀ i, ∑ j, N i j * x₀ j = 0 := fun i => by
          simp only [N, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          change (∑ j, M' i j * x₀ j) + β i * d = 0
          dsimp only [β]
          field_simp [hd_ne]
          ring
        have hc'x₀ : ∑ j, c' j * x₀ j = 0 := by
          simp only [c', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          change (∑ j, c j * x₀ j) - α * d = 0
          dsimp only [α]
          field_simp [hd_ne]
          ring
        rcases ih N c' with ⟨y', hy', hsum'⟩ | ⟨z, hz, hcz⟩
        · left
          refine ⟨Fin.cons (α + ∑ i, y' i * β i) y', ?_, fun j => ?_⟩
          · refine Fin.cases ?_ hy'
            exact add_nonneg (le_of_lt hα_pos)
              (Finset.sum_nonneg fun i _ => mul_nonneg (hy' i) (hβ_nonneg i))
          · rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have h1 := hsum' j
            simp only [N, mul_add, Finset.sum_add_distrib, c'] at h1
            have h2 : ∑ i : Fin m, y' i * (β i * a j) = (∑ i : Fin m, y' i * β i) * a j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
            change (α + ∑ i : Fin m, y' i * β i) * a j + ∑ i : Fin m, y' i * M' i j = c j
            linarith
        · right
          let t : ℝ := -(∑ j, a j * z j) / d
          let x : Fin n → ℝ := fun j => z j + t * x₀ j
          have hax : ∑ j, a j * x j = 0 := by
            calc
              ∑ j, a j * x j
                = (∑ j, a j * z j) + t * (∑ j, a j * x₀ j) := by
                    simp only [x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                    congr 1
                    refine Finset.sum_congr rfl fun j _ => by ring
              _ = (∑ j, a j * z j) + t * d := rfl
              _ = 0 := by dsimp only [t]; field_simp [hd_ne]; ring
          refine ⟨x, fun i => ?_, ?_⟩
          · cases i using Fin.cases with
            | zero => exact le_of_eq hax.symm
            | succ i =>
              have hM'x : ∑ j, M' i j * x j = ∑ j, N i j * z j := by
                calc
                  ∑ j, M' i j * x j
                    = ∑ j, (N i j * z j + t * (N i j * x₀ j) - β i * (a j * x j)) := by
                        refine Finset.sum_congr rfl fun j _ => ?_
                        dsimp only [N, x]; ring
                  _ = (∑ j, N i j * z j) + t * (∑ j, N i j * x₀ j) - β i * (∑ j, a j * x j) := by
                        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                          ← Finset.mul_sum]
                  _ = ∑ j, N i j * z j := by rw [hNx₀ i, hax]; ring
              change 0 ≤ ∑ j, M' i j * x j
              rw [hM'x]
              exact hz i
          · have hcx : ∑ j, c j * x j = ∑ j, c' j * z j := by
              calc
                ∑ j, c j * x j
                  = ∑ j, (c' j * z j + t * (c' j * x₀ j) + α * (a j * x j)) := by
                      refine Finset.sum_congr rfl fun j _ => ?_
                      dsimp only [c', x]; ring
                _ = (∑ j, c' j * z j) + t * (∑ j, c' j * x₀ j) + α * (∑ j, a j * x j) := by
                      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                        ← Finset.mul_sum]
                _ = ∑ j, c' j * z j := by rw [hc'x₀, hax]; ring
            rw [hcx]
            exact hcz

/-- Affine Farkas lemma via `(t, y)` homogenization: any valid linear inequality on a nonempty
    polyhedron `{y | E y = f, G y ≤ h}` is a nonnegative combination of the inequalities plus
    linear combination of equalities and nonnegative constant slack `δ`. -/
theorem affine_farkas_system :
    ∀ {p m k : ℕ} (E : Fin p → Fin k → ℝ) (f : Fin p → ℝ)
      (G : Fin m → Fin k → ℝ) (h : Fin m → ℝ) (a : Fin k → ℝ) (β : ℝ),
      (∃ y₀ : Fin k → ℝ, (∀ j, ∑ l, E j l * y₀ l = f j) ∧ (∀ r, ∑ l, G r l * y₀ l ≤ h r)) →
      (∀ y : Fin k → ℝ, (∀ j, ∑ l, E j l * y l = f j) → (∀ r, ∑ l, G r l * y l ≤ h r) →
        ∑ l, a l * y l ≤ β) →
      ∃ (μ : Fin p → ℝ) (lam : Fin m → ℝ) (δ : ℝ),
        (∀ r, 0 ≤ lam r) ∧ 0 ≤ δ ∧
        (∀ l, a l = ∑ j, μ j * E j l + ∑ r, lam r * G r l) ∧
        β = ∑ j, μ j * f j + ∑ r, lam r * h r + δ := by
  intro p m k E f G h a β ⟨y₀, hy₀E, hy₀G⟩ himp
  let e : Fin ((p + p) + (m + 1)) ≃ (Fin p ⊕ Fin p) ⊕ (Fin m ⊕ Fin 1) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)
  let M : Fin ((p + p) + (m + 1)) → Fin (k + 1) → ℝ := fun row =>
    (e row).elim
      (Sum.elim (fun j => Fin.cons (-f j) (E j)) (fun j => Fin.cons (f j) (fun l => -E j l)))
      (Sum.elim (fun r => Fin.cons (h r) (fun l => -G r l)) (fun _ => Fin.cons 1 0))
  let c : Fin (k + 1) → ℝ := Fin.cons β (fun l => -a l)
  rcases fourier_motzkin_farkas M c with ⟨u, hu0, hu_sum⟩ | ⟨xt, hxt_M, hxt_c⟩
  · let αp : Fin p → ℝ := fun j => u (e.symm (Sum.inl (Sum.inl j)))
    let αn : Fin p → ℝ := fun j => u (e.symm (Sum.inl (Sum.inr j)))
    let lam : Fin m → ℝ := fun r => u (e.symm (Sum.inr (Sum.inl r)))
    let δ : ℝ := u (e.symm (Sum.inr (Sum.inr 0)))
    refine ⟨fun j => αn j - αp j, lam, δ, fun r => hu0 _, hu0 _, ?_, ?_⟩
    · intro l
      have h1 := hu_sum l.succ
      have hs : (∑ s : (Fin p ⊕ Fin p) ⊕ (Fin m ⊕ Fin 1), u (e.symm s) * M (e.symm s) l.succ) =
          ∑ i : Fin ((p + p) + (m + 1)), u i * M i l.succ :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [← hs, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Fin.cons_succ,
        Fin.sum_univ_one, Pi.zero_apply, mul_zero, add_zero, c] at h1
      have hcoord : (∑ j : Fin p, (αn j - αp j) * E j l) + ∑ r : Fin m, lam r * G r l =
          -(∑ j : Fin p, αp j * E j l + ∑ j : Fin p, αn j * (-E j l) +
            ∑ r : Fin m, lam r * (-G r l)) := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
        ring
      dsimp only [αp, αn, lam] at hcoord
      rw [hcoord, h1]
      ring
    · have h0 := hu_sum 0
      have hs : (∑ s : (Fin p ⊕ Fin p) ⊕ (Fin m ⊕ Fin 1), u (e.symm s) * M (e.symm s) 0) =
          ∑ i : Fin ((p + p) + (m + 1)), u i * M i 0 :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [← hs, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero,
        Fin.sum_univ_one, mul_one, c] at h0
      have hsum_eq : (∑ j : Fin p, (αn j - αp j) * f j) + (∑ r : Fin m, lam r * h r) + δ =
          (∑ j : Fin p, αp j * (-f j) + ∑ j : Fin p, αn j * f j) +
            ((∑ r : Fin m, lam r * h r) + δ) := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
        ring
      dsimp only [αp, αn, lam, δ] at hsum_eq
      rw [hsum_eq, h0]
  · exfalso
    let t : ℝ := xt 0
    let y : Fin k → ℝ := fun l => xt l.succ
    have hE1 : ∀ j, 0 ≤ (-f j) * t + ∑ l, E j l * y l := fun j => by
      have h := hxt_M (e.symm (Sum.inl (Sum.inl j)))
      rw [Fin.sum_univ_succ] at h
      simpa [M, t, y] using h
    have hE2 : ∀ j, 0 ≤ f j * t + ∑ l, (-E j l) * y l := fun j => by
      have h := hxt_M (e.symm (Sum.inl (Sum.inr j)))
      rw [Fin.sum_univ_succ] at h
      simpa [M, t, y] using h
    have hE : ∀ j, ∑ l, E j l * y l = f j * t := fun j => by
      have h1 := hE1 j; have h2 := hE2 j
      simp only [neg_mul, Finset.sum_neg_distrib] at h2
      linarith
    have hG : ∀ r, ∑ l, G r l * y l ≤ h r * t := fun r => by
      have h := hxt_M (e.symm (Sum.inr (Sum.inl r)))
      rw [Fin.sum_univ_succ] at h
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inr, Sum.elim_inl, Fin.cons_succ,
        Fin.cons_zero, neg_mul, Finset.sum_neg_distrib] at h
      linarith
    have ht0 : 0 ≤ t := by
      have h := hxt_M (e.symm (Sum.inr (Sum.inr 0)))
      rw [Fin.sum_univ_succ] at h
      simpa [M, t] using h
    have hc_lt : β * t < ∑ l, a l * y l := by
      rw [Fin.sum_univ_succ] at hxt_c
      simp only [c, Fin.cons_zero, Fin.cons_succ, neg_mul, Finset.sum_neg_distrib] at hxt_c
      linarith
    rcases lt_or_eq_of_le ht0 with ht_pos | ht_zero
    · let y' : Fin k → ℝ := fun l => y l / t
      have hEy' : ∀ j, ∑ l, E j l * y' l = f j := fun j => by
        simp only [y', ← mul_div_assoc, ← Finset.sum_div, hE j]
        field_simp [ne_of_gt ht_pos]
      have hGy' : ∀ r, ∑ l, G r l * y' l ≤ h r := fun r => by
        simp only [y', ← mul_div_assoc, ← Finset.sum_div]
        exact (div_le_iff₀ ht_pos).mpr (hG r)
      have hay' : ∑ l, a l * y' l ≤ β := himp y' hEy' hGy'
      have hmul : ∑ l, a l * y l ≤ β * t := by
        calc
          ∑ l, a l * y l = (∑ l, a l * y' l) * t := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            dsimp only [y']; field_simp [ne_of_gt ht_pos]
          _ ≤ β * t := mul_le_mul_of_nonneg_right hay' ht0
      linarith
    · simp only [← ht_zero, mul_zero] at hE hG hc_lt
      have hay_pos : 0 < ∑ l, a l * y l := hc_lt
      let s : ℝ := max 0 ((β - (∑ l, a l * y₀ l) + 1) / (∑ l, a l * y l))
      have hs0 : 0 ≤ s := le_max_left _ _
      let y' : Fin k → ℝ := fun l => y₀ l + s * y l
      have hEy' : ∀ j, ∑ l, E j l * y' l = f j := fun j => by
        calc
          ∑ l, E j l * y' l = (∑ l, E j l * y₀ l) + s * (∑ l, E j l * y l) := by
            simp only [y', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun l _ => by ring
          _ = f j := by rw [hy₀E j, hE j, mul_zero, add_zero]
      have hGy' : ∀ r, ∑ l, G r l * y' l ≤ h r := fun r => by
        calc
          ∑ l, G r l * y' l
            = (∑ l, G r l * y₀ l) + s * (∑ l, G r l * y l) := by
                simp only [y', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun l _ => by ring
          _ ≤ h r + s * 0 := add_le_add (hy₀G r) (mul_le_mul_of_nonneg_left (hG r) hs0)
          _ = h r := by ring
      have hay' : ∑ l, a l * y' l ≤ β := himp y' hEy' hGy'
      have hbig : β + 1 ≤ ∑ l, a l * y' l := by
        have hs_ge : (β - (∑ l, a l * y₀ l) + 1) / (∑ l, a l * y l) ≤ s := le_max_right _ _
        have hmul := (div_le_iff₀ hay_pos).mp hs_ge
        calc
          β + 1 = (∑ l, a l * y₀ l) + (β - (∑ l, a l * y₀ l) + 1) := by ring
          _ ≤ (∑ l, a l * y₀ l) + s * (∑ l, a l * y l) := by linarith
          _ = ∑ l, a l * y' l := by
            simp only [y', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun l _ => by ring
      linarith

/-- Conic-`1` Farkas lemma for bounded projected polyhedra with at least two distinct points. -/
theorem affine_farkas_const_one :
    ∀ {p m k d : ℕ} (E : Fin p → Fin k → ℝ) (f : Fin p → ℝ)
      (G : Fin m → Fin k → ℝ) (h : Fin m → ℝ)
      (C : Fin d → Fin k → ℝ) (c₀ : Fin d → ℝ) (B : ℝ),
      (∀ y : Fin k → ℝ, (∀ j, ∑ l, E j l * y l = f j) → (∀ r, ∑ l, G r l * y l ≤ h r) →
        ∀ q, |c₀ q + ∑ l, C q l * y l| ≤ B) →
      (∃ y₁ y₂ : Fin k → ℝ,
        (∀ j, ∑ l, E j l * y₁ l = f j) ∧ (∀ r, ∑ l, G r l * y₁ l ≤ h r) ∧
        (∀ j, ∑ l, E j l * y₂ l = f j) ∧ (∀ r, ∑ l, G r l * y₂ l ≤ h r) ∧
        (fun q => c₀ q + ∑ l, C q l * y₁ l) ≠ (fun q => c₀ q + ∑ l, C q l * y₂ l)) →
      ∃ (μ : Fin p → ℝ) (lam : Fin m → ℝ),
        (∀ r, 0 ≤ lam r) ∧
        (∀ l, ∑ j, μ j * E j l + ∑ r, lam r * G r l = 0) ∧
        (∑ j, μ j * f j + ∑ r, lam r * h r = 1) := by
  intro p m k d E f G h C c₀ B hbdd ⟨y₁, y₂, hE1, hG1, hE2, hG2, hne⟩
  let e : Fin ((p + p) + m) ≃ (Fin p ⊕ Fin p) ⊕ Fin m :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin m)))
  let M : Fin ((p + p) + m) → Fin (k + 1) → ℝ := fun row =>
    (e row).elim
      (Sum.elim (fun j => Fin.cons (-f j) (E j)) (fun j => Fin.cons (f j) (fun l => -E j l)))
      (fun r => Fin.cons (h r) (fun l => -G r l))
  let c : Fin (k + 1) → ℝ := Fin.cons 1 0
  rcases fourier_motzkin_farkas M c with ⟨u, hu0, hu_sum⟩ | ⟨xt, hxt_M, hxt_c⟩
  · let αp : Fin p → ℝ := fun j => u (e.symm (Sum.inl (Sum.inl j)))
    let αn : Fin p → ℝ := fun j => u (e.symm (Sum.inl (Sum.inr j)))
    let lam : Fin m → ℝ := fun r => u (e.symm (Sum.inr r))
    refine ⟨fun j => αn j - αp j, lam, fun r => hu0 _, ?_, ?_⟩
    · intro l
      have h1 := hu_sum l.succ
      have hs : (∑ s : (Fin p ⊕ Fin p) ⊕ Fin m, u (e.symm s) * M (e.symm s) l.succ) =
          ∑ i : Fin ((p + p) + m), u i * M i l.succ :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [← hs, Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Fin.cons_succ,
        Pi.zero_apply, c] at h1
      have hcoord : (∑ j : Fin p, (αn j - αp j) * E j l) + ∑ r : Fin m, lam r * G r l =
          -(∑ j : Fin p, αp j * E j l + ∑ j : Fin p, αn j * (-E j l) +
            ∑ r : Fin m, lam r * (-G r l)) := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
        ring
      dsimp only [αp, αn, lam] at hcoord
      rw [hcoord, h1, neg_zero]
    · have h0 := hu_sum 0
      have hs : (∑ s : (Fin p ⊕ Fin p) ⊕ Fin m, u (e.symm s) * M (e.symm s) 0) =
          ∑ i : Fin ((p + p) + m), u i * M i 0 :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [← hs, Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, c] at h0
      have hsum_eq : (∑ j : Fin p, (αn j - αp j) * f j) + ∑ r : Fin m, lam r * h r =
          (∑ j : Fin p, αp j * (-f j) + ∑ j : Fin p, αn j * f j) + ∑ r : Fin m, lam r * h r := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
        ring
      dsimp only [αp, αn, lam] at hsum_eq
      rw [hsum_eq, h0]
  · exfalso
    let t : ℝ := xt 0
    let y : Fin k → ℝ := fun l => xt l.succ
    have ht_neg : t < 0 := by
      rw [Fin.sum_univ_succ] at hxt_c
      simpa [c, t] using hxt_c
    have htE1 : ∀ j, 0 ≤ (-f j) * t + ∑ l, E j l * y l := fun j => by
      have h := hxt_M (e.symm (Sum.inl (Sum.inl j)))
      rw [Fin.sum_univ_succ] at h
      simpa [M, t, y] using h
    have htE2 : ∀ j, 0 ≤ f j * t + ∑ l, (-E j l) * y l := fun j => by
      have h := hxt_M (e.symm (Sum.inl (Sum.inr j)))
      rw [Fin.sum_univ_succ] at h
      simpa [M, t, y] using h
    have hE : ∀ j, ∑ l, E j l * y l = f j * t := fun j => by
      have h1 := htE1 j; have h2 := htE2 j
      simp only [neg_mul, Finset.sum_neg_distrib] at h2
      linarith
    have hG : ∀ r, ∑ l, G r l * y l ≤ h r * t := fun r => by
      have h := hxt_M (e.symm (Sum.inr r))
      rw [Fin.sum_univ_succ] at h
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inr, Fin.cons_succ, Fin.cons_zero, neg_mul,
        Finset.sum_neg_distrib] at h
      linarith
    let w : Fin k → ℝ := fun l => y l / t
    have hEw : ∀ j, ∑ l, E j l * w l = f j := fun j => by
      simp only [w, ← mul_div_assoc, ← Finset.sum_div, hE j]
      field_simp [ne_of_lt ht_neg]
    have hGw : ∀ r, h r ≤ ∑ l, G r l * w l := fun r => by
      simp only [w, ← mul_div_assoc, ← Finset.sum_div]
      exact (le_div_iff_of_neg ht_neg).mpr (hG r)
    have hproj_eq : ∀ (y0 : Fin k → ℝ),
        (∀ j, ∑ l, E j l * y0 l = f j) → (∀ r, ∑ l, G r l * y0 l ≤ h r) →
        ∀ q, c₀ q + ∑ l, C q l * y0 l = c₀ q + ∑ l, C q l * w l := by
      intro y0 hy0E hy0G q
      by_contra hdiff
      let diff : ℝ := (c₀ q + ∑ l, C q l * y0 l) - (c₀ q + ∑ l, C q l * w l)
      have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hdiff
      let s : ℝ := (2 * |B| + |c₀ q + ∑ l, C q l * y0 l| + 1) / |diff|
      have hs0 : 0 ≤ s := div_nonneg (by positivity) (abs_nonneg _)
      let ys : Fin k → ℝ := fun l => y0 l + s * (y0 l - w l)
      have hlin : ∀ (g : Fin k → ℝ), ∑ l, g l * ys l =
          (∑ l, g l * y0 l) + s * ((∑ l, g l * y0 l) - (∑ l, g l * w l)) := fun g => by
        calc
          ∑ l, g l * ys l
            = ∑ l, (g l * y0 l + s * (g l * y0 l - g l * w l)) :=
                Finset.sum_congr rfl fun l _ => by dsimp only [ys]; ring
          _ = (∑ l, g l * y0 l) + s * ((∑ l, g l * y0 l) - (∑ l, g l * w l)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hEys : ∀ j, ∑ l, E j l * ys l = f j := fun j => by
        rw [hlin (E j), hy0E j, hEw j]; ring
      have hGys : ∀ r, ∑ l, G r l * ys l ≤ h r := fun r => by
        rw [hlin (G r)]
        calc
          (∑ l, G r l * y0 l) + s * ((∑ l, G r l * y0 l) - (∑ l, G r l * w l))
            ≤ h r + s * 0 :=
              add_le_add (hy0G r) (mul_le_mul_of_nonneg_left (sub_nonpos.mpr ((hy0G r).trans (hGw r))) hs0)
          _ = h r := by ring
      have hb := hbdd ys hEys hGys q
      have hval : c₀ q + ∑ l, C q l * ys l = (c₀ q + ∑ l, C q l * y0 l) + s * diff := by
        rw [hlin (C q)]; dsimp only [diff]; ring
      have hmul : s * |diff| = 2 * |B| + |c₀ q + ∑ l, C q l * y0 l| + 1 := by
        dsimp only [s]; field_simp [abs_ne_zero.mpr hdiff_ne]
      have htri : 2 * |B| + 1 ≤ |c₀ q + ∑ l, C q l * ys l| := by
        rw [hval]
        have h1 : s * |diff| - |c₀ q + ∑ l, C q l * y0 l| ≤
            |(c₀ q + ∑ l, C q l * y0 l) + s * diff| := by
          have hsub := abs_sub_abs_le_abs_sub (s * diff) (-(c₀ q + ∑ l, C q l * y0 l))
          rw [abs_neg, abs_mul, abs_of_nonneg hs0, sub_neg_eq_add, add_comm (s * diff)] at hsub
          exact hsub
        linarith
      linarith [le_abs_self B, abs_nonneg B]
    apply hne
    ext q
    rw [hproj_eq y₁ hE1 hG1 q, hproj_eq y₂ hE2 hG2 q]

end Farkas

/-! ## Section 3: Polytopes & Both Directions of Geometric Yannakakis -/

section Yannakakis

private lemma sum_fin_add_mul {d r : ℕ} (f₁ : Fin d → ℝ) (f₂ : Fin r → ℝ) (y : Fin (d + r) → ℝ) :
    ∑ l : Fin (d + r), (finSumFinEquiv.symm l).elim f₁ f₂ * y l =
      ∑ a, f₁ a * y (finSumFinEquiv (Sum.inl a)) +
      ∑ k, f₂ k * y (finSumFinEquiv (Sum.inr k)) := by
  rw [← Fintype.sum_equiv finSumFinEquiv
    (fun u => u.elim f₁ f₂ * y (finSumFinEquiv u))
    (fun l => (finSumFinEquiv.symm l).elim f₁ f₂ * y l) (fun _ => by simp),
    Fintype.sum_sum_type]
  simp

private lemma sum_fin_mul_prod {V₁ V₂ : ℕ} (f : Fin V₁ → Fin V₂ → ℝ) :
    ∑ v : Fin (V₁ * V₂), f (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2 =
      ∑ v₁ : Fin V₁, ∑ v₂ : Fin V₂, f v₁ v₂ := by
  rw [← Fintype.sum_equiv finProdFinEquiv (fun p : Fin V₁ × Fin V₂ => f p.1 p.2)
    (fun v => f (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2) (fun _ => by simp),
    Fintype.sum_prod_type]

private lemma sum_mul_slack_eq {p r q : ℕ} (E : Fin p → Fin q → ℝ) (f : Fin p → ℝ)
    (G : Fin r → Fin q → ℝ) (h : Fin r → ℝ) (y : Fin q → ℝ)
    (hyE : ∀ j, ∑ l, E j l * y l = f j) (μ : Fin p → ℝ) (lam : Fin r → ℝ)
    (a : Fin q → ℝ) (β δ : ℝ)
    (ha : ∀ l, a l = ∑ j, μ j * E j l + ∑ s, lam s * G s l)
    (hβ : β = ∑ j, μ j * f j + ∑ s, lam s * h s + δ) :
    ∑ s, lam s * (h s - ∑ l, G s l * y l) = β - δ - ∑ l, a l * y l := by
  have h1 : ∑ s, lam s * (h s - ∑ l, G s l * y l) =
      (∑ s, lam s * h s) - ∑ l, (∑ s, lam s * G s l) * y l := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h2 : ∑ l, (∑ s, lam s * G s l) * y l =
      (∑ l, a l * y l) - ∑ j, μ j * f j := by
    have hsub : ∀ l, ∑ s, lam s * G s l = a l - ∑ j, μ j * E j l := fun l => by linarith [ha l]
    simp_rw [hsub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : ∑ l, μ j * E j l * y l = μ j * ∑ l, E j l * y l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hmul, hyE j]
  rw [h1, h2]
  linarith

/-- A polytope given by `{x | A x ≤ b} = conv(range vert)` with `0 < V`. -/
structure PolytopeRep (d I V : ℕ) where
  A : Fin I → Fin d → ℝ
  b : Fin I → ℝ
  vert : Fin V → Fin d → ℝ
  nonempty_V : 0 < V
  hset : {x : Fin d → ℝ | ∀ i, ∑ j, A i j * x j ≤ b i} = convexHull ℝ (Set.range vert)

def PolytopeRep.polySet {d I V : ℕ} (P : PolytopeRep d I V) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ i, ∑ j, P.A i j * x j ≤ P.b i}

lemma PolytopeRep.vert_mem {d I V : ℕ} (P : PolytopeRep d I V) (v : Fin V) :
    P.vert v ∈ P.polySet := by
  change P.vert v ∈ {x : Fin d → ℝ | ∀ i, ∑ j, P.A i j * x j ≤ P.b i}
  rw [P.hset]
  exact subset_convexHull ℝ (Set.range P.vert) ⟨v, rfl⟩

lemma PolytopeRep.mem_polySet_iff_weights {d I V : ℕ} (P : PolytopeRep d I V) (x : Fin d → ℝ) :
    x ∈ P.polySet ↔ ∃ lam : Fin V → ℝ, (∀ v, 0 ≤ lam v) ∧ (∑ v, lam v = 1) ∧
      ∀ a, x a = ∑ v, lam v * P.vert v a := by
  constructor
  · intro hx
    change x ∈ {x : Fin d → ℝ | ∀ i, ∑ j, P.A i j * x j ≤ P.b i} at hx
    rw [P.hset, convexHull_range_eq_exists_affineCombination] at hx
    rcases hx with ⟨s, w, hw0, hw1, rfl⟩
    refine ⟨fun v => if v ∈ s then w v else 0,
      fun v => by by_cases hv : v ∈ s <;> simp [hv, hw0], ?_, fun a => ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ s) (fun v _ hv => by simp [hv])]
      exact (Finset.sum_congr rfl fun v hv => by simp [hv]).trans hw1
    · rw [Finset.affineCombination_eq_linear_combination s P.vert w hw1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun v _ hv => by simp [hv])]
      exact Finset.sum_congr rfl fun v hv => by simp [hv]
  · rintro ⟨lam, hlam0, hlam1, hx⟩
    change x ∈ {x : Fin d → ℝ | ∀ i, ∑ j, P.A i j * x j ≤ P.b i}
    rw [P.hset]
    have hxvec : ∑ v : Fin V, lam v • P.vert v = x := by
      ext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx a]
    exact mem_convexHull_of_exists_fintype lam P.vert hlam0 hlam1 (fun v => ⟨v, rfl⟩) hxvec

lemma PolytopeRep.bounded_exists {d I V : ℕ} (P : PolytopeRep d I V) :
    ∃ B : ℝ, ∀ x ∈ P.polySet, ∀ a : Fin d, |x a| ≤ B := by
  refine ⟨∑ v : Fin V, ∑ a : Fin d, |P.vert v a|, fun x hx a => ?_⟩
  rcases (P.mem_polySet_iff_weights x).mp hx with ⟨lam, hlam0, hlam1, hx⟩
  rw [hx a]
  calc
    |∑ v : Fin V, lam v * P.vert v a|
      ≤ ∑ v : Fin V, |lam v * P.vert v a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v : Fin V, lam v * |P.vert v a| :=
        Finset.sum_congr rfl fun v _ => by rw [abs_mul, abs_of_nonneg (hlam0 v)]
    _ ≤ ∑ v : Fin V, 1 * |P.vert v a| :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
          (by linarith [Finset.single_le_sum (fun u _ => hlam0 u) (Finset.mem_univ v)]) (abs_nonneg _)
    _ ≤ ∑ v : Fin V, ∑ a' : Fin d, |P.vert v a'| :=
        Finset.sum_le_sum fun v _ => by
          rw [one_mul]
          exact Finset.single_le_sum (fun a' _ => abs_nonneg (P.vert v a')) (Finset.mem_univ a)

/-- Slack matrix `S_P(i, v) = b_i - ⟨A_i, vert_v⟩` of a `PolytopeRep`. -/
def slackMatrix {d I V : ℕ} (P : PolytopeRep d I V) : Matrix (Fin I) (Fin V) ℝ :=
  fun i v => P.b i - ∑ j, P.A i j * P.vert v j

lemma slackMatrix_nonneg {d I V : ℕ} (P : PolytopeRep d I V) :
    ∀ i v, 0 ≤ slackMatrix P i v :=
  fun i v => sub_nonneg.mpr (P.vert_mem v i)

/-- Extended formulation of `P` using `r` linear inequalities and `p` equalities in `q` variables. -/
structure ExtendedFormulation {d I V : ℕ} (P : PolytopeRep d I V) (r : ℕ) where
  q : ℕ
  p : ℕ
  E : Fin p → Fin q → ℝ
  f : Fin p → ℝ
  G : Fin r → Fin q → ℝ
  h : Fin r → ℝ
  C : Fin d → Fin q → ℝ
  c₀ : Fin d → ℝ
  hproj : P.polySet = {x : Fin d → ℝ | ∃ y : Fin q → ℝ,
    (∀ j, ∑ l, E j l * y l = f j) ∧
    (∀ s, ∑ l, G s l * y l ≤ h s) ∧
    (∀ a, x a = c₀ a + ∑ l, C a l * y l)}

/-- Extension complexity `xc P` as `sInf` of feasible inequality counts. -/
noncomputable def xc {d I V : ℕ} (P : PolytopeRep d I V) : ℕ :=
  sInf {r : ℕ | Nonempty (ExtendedFormulation P r)}

theorem xc_le_of_ef {d I V r : ℕ} {P : PolytopeRep d I V} (EF : ExtendedFormulation P r) :
    xc P ≤ r :=
  Nat.sInf_le ⟨EF⟩

/-- Slack-matrix lift: any rank-`r` nonnegative factorization of `slackMatrix P` yields an EF of size `r`. -/
noncomputable def extendedFormulation_of_nonnegFact {d I V r : ℕ} (P : PolytopeRep d I V)
    (F : NonnegFact (slackMatrix P) r) : ExtendedFormulation P r := by
  refine ⟨d + r, I,
    fun i l => (finSumFinEquiv.symm l).elim (fun a => P.A i a) (fun k => F.U k i), P.b,
    fun s l => (finSumFinEquiv.symm l).elim (fun _ => 0) (fun k => if k = s then -1 else 0), 0,
    fun a l => (finSumFinEquiv.symm l).elim (fun a' => if a' = a then 1 else 0) (fun _ => 0), 0, ?_⟩
  ext x; constructor
  · intro hx
    rcases (P.mem_polySet_iff_weights x).mp hx with ⟨lam, hlam0, hlam1, hx_eq⟩
    refine ⟨fun l => (finSumFinEquiv.symm l).elim x (fun k => ∑ v, F.V k v * lam v),
      fun i => ?_, fun s => ?_, fun a => ?_⟩
    · rw [sum_fin_add_mul]; simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      have h1 : ∑ a, P.A i a * x a = ∑ v, lam v * ∑ a, P.A i a * P.vert v a := by
        simp_rw [hx_eq, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => by simp_rw [← mul_left_comm]
      have h2 : ∑ k, F.U k i * ∑ v, F.V k v * lam v = ∑ v, lam v * slackMatrix P i v := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← F.decomp i v, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      calc ∑ v, (lam v * ∑ a, P.A i a * P.vert v a + lam v * slackMatrix P i v)
        _ = (∑ v, lam v) * P.b i := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun v _ => by simp only [slackMatrix]; ring
        _ = P.b i := by rw [hlam1, one_mul]
    · rw [sum_fin_add_mul]; simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero, zero_add, Pi.zero_apply]
      have hite : ∀ k : Fin r, (if k = s then (-1 : ℝ) else 0) * ∑ v, F.V k v * lam v =
          if k = s then -(∑ v, F.V s v * lam v) else 0 := fun k => by
        by_cases hk : k = s <;> simp [hk]
      simp_rw [hite]; rw [Finset.sum_ite_eq']; simp
      exact Finset.sum_nonneg fun v _ => mul_nonneg (F.V_nonneg s v) (hlam0 v)
    · rw [sum_fin_add_mul]; simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply, zero_add]
      have hite : ∀ a' : Fin d, (if a' = a then (1 : ℝ) else 0) * x a' =
          if a' = a then x a else 0 := fun a' => by by_cases ha : a' = a <;> simp [ha]
      simp_rw [hite]; rw [Finset.sum_ite_eq']; simp
  · rintro ⟨y, hE, hG, hC⟩ i
    have hE' := hE i; rw [sum_fin_add_mul] at hE'
    have hx_eq : ∀ a : Fin d, x a = y (finSumFinEquiv (Sum.inl a)) := fun a => by
      have ha := hC a; rw [sum_fin_add_mul] at ha
      simp only [Pi.zero_apply, zero_add, zero_mul, Finset.sum_const_zero, add_zero] at ha
      have h : ∀ a' : Fin d, (if a' = a then (1 : ℝ) else 0) * y (finSumFinEquiv (Sum.inl a')) =
          if a' = a then y (finSumFinEquiv (Sum.inl a)) else 0 := fun a' => by
        by_cases h : a' = a <;> simp [h]
      simp_rw [h] at ha; rw [Finset.sum_ite_eq'] at ha; simpa using ha
    have hz0 : ∀ k : Fin r, 0 ≤ y (finSumFinEquiv (Sum.inr k)) := fun k => by
      have hk := hG k; rw [sum_fin_add_mul] at hk
      simp only [zero_mul, Finset.sum_const_zero, zero_add, Pi.zero_apply] at hk
      have h : ∀ k' : Fin r, (if k' = k then (-1 : ℝ) else 0) * y (finSumFinEquiv (Sum.inr k')) =
          if k' = k then -y (finSumFinEquiv (Sum.inr k)) else 0 := fun k' => by
        by_cases h : k' = k <;> simp [h]
      simp_rw [h] at hk; rw [Finset.sum_ite_eq'] at hk; simp at hk; simpa using hk
    have hU : 0 ≤ ∑ k : Fin r, F.U k i * y (finSumFinEquiv (Sum.inr k)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (F.U_nonneg k i) (hz0 k)
    simp_rw [hx_eq]; linarith

theorem exists_extendedFormulation {d I V : ℕ} (P : PolytopeRep d I V) :
    Nonempty (ExtendedFormulation P (xc P)) := by
  classical
  obtain ⟨F⟩ := nonnegFact_of_nonneg (slackMatrix P) (slackMatrix_nonneg P)
  exact Nat.sInf_mem (⟨Fintype.card (Fin I), ⟨extendedFormulation_of_nonnegFact P F⟩⟩ : {r : ℕ | Nonempty (ExtendedFormulation P r)}.Nonempty)

theorem xc_le_nonnegRank {d I V : ℕ} (P : PolytopeRep d I V) :
    xc P ≤ nonnegRank (slackMatrix P) := by
  obtain ⟨F⟩ := exists_nonnegFact_of_nonneg (slackMatrix P) (slackMatrix_nonneg P)
  exact xc_le_of_ef (extendedFormulation_of_nonnegFact P F)

lemma nonnegFact_of_ef_of_two_verts {d I V r : ℕ} (P : PolytopeRep d I V)
    (EF : ExtendedFormulation P r) (hv : ∃ v₁ v₂ : Fin V, P.vert v₁ ≠ P.vert v₂) :
    Nonempty (NonnegFact (slackMatrix P) r) := by
  rcases hv with ⟨v₁, v₂, hne⟩
  have hy_vert : ∀ v : Fin V, ∃ y : Fin EF.q → ℝ,
      (∀ j, ∑ l, EF.E j l * y l = EF.f j) ∧
      (∀ s, ∑ l, EF.G s l * y l ≤ EF.h s) ∧
      (∀ a, P.vert v a = EF.c₀ a + ∑ l, EF.C a l * y l) := fun v => by
    have hm := P.vert_mem v
    rwa [EF.hproj] at hm
  choose yv hyE hyG hyC using hy_vert
  obtain ⟨B, hB⟩ := P.bounded_exists
  have hbdd : ∀ y : Fin EF.q → ℝ, (∀ j, ∑ l, EF.E j l * y l = EF.f j) →
      (∀ s, ∑ l, EF.G s l * y l ≤ EF.h s) → ∀ a, |EF.c₀ a + ∑ l, EF.C a l * y l| ≤ B := by
    intro y hE hG a
    exact hB _ (by rw [EF.hproj]; exact ⟨y, hE, hG, fun _ => rfl⟩) a
  have hneq : (fun a => EF.c₀ a + ∑ l, EF.C a l * yv v₁ l) ≠
      (fun a => EF.c₀ a + ∑ l, EF.C a l * yv v₂ l) := by
    intro heq; apply hne; ext a; rw [hyC v₁ a, hyC v₂ a]; exact congr_fun heq a
  obtain ⟨μ₀, lam₀, hlam₀0, hlam₀G, hlam₀h⟩ :=
    affine_farkas_const_one EF.E EF.f EF.G EF.h EF.C EF.c₀ B hbdd
      ⟨yv v₁, yv v₂, hyE v₁, hyG v₁, hyE v₂, hyG v₂, hneq⟩
  have hfarkas : ∀ i : Fin I, ∃ (μ : Fin EF.p → ℝ) (lam : Fin r → ℝ) (δ : ℝ),
      (∀ s, 0 ≤ lam s) ∧ 0 ≤ δ ∧
      (∀ l, (∑ a, P.A i a * EF.C a l) = ∑ j, μ j * EF.E j l + ∑ s, lam s * EF.G s l) ∧
      (P.b i - ∑ a, P.A i a * EF.c₀ a) = ∑ j, μ j * EF.f j + ∑ s, lam s * EF.h s + δ := by
    intro i
    refine affine_farkas_system EF.E EF.f EF.G EF.h
      (fun l => ∑ a, P.A i a * EF.C a l) (P.b i - ∑ a, P.A i a * EF.c₀ a)
      ⟨yv v₁, hyE v₁, hyG v₁⟩ ?_
    intro y hE hG
    have hAx := (show (fun a => EF.c₀ a + ∑ l, EF.C a l * y l) ∈ P.polySet by
      rw [EF.hproj]; exact ⟨y, hE, hG, fun _ => rfl⟩) i
    simp only [mul_add, Finset.sum_add_distrib] at hAx
    have hswap : ∑ a : Fin d, P.A i a * ∑ l : Fin EF.q, EF.C a l * y l =
        ∑ l : Fin EF.q, (∑ a : Fin d, P.A i a * EF.C a l) * y l := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    linarith
  choose μ lam δ hlam0 hδ0 hlamG hlamh using hfarkas
  refine ⟨⟨fun s i => lam i s + δ i * lam₀ s, fun s v => EF.h s - ∑ l, EF.G s l * yv v l,
    fun s i => add_nonneg (hlam0 i s) (mul_nonneg (hδ0 i) (hlam₀0 s)),
    fun s v => sub_nonneg.mpr (hyG v s), fun i v => ?_⟩⟩
  have hpart1 := sum_mul_slack_eq EF.E EF.f EF.G EF.h (yv v) (hyE v) (μ i) (lam i)
    (fun l => ∑ a, P.A i a * EF.C a l) (P.b i - ∑ a, P.A i a * EF.c₀ a) (δ i)
    (hlamG i) (hlamh i)
  have hpart0 := sum_mul_slack_eq EF.E EF.f EF.G EF.h (yv v) (hyE v) μ₀ lam₀
    0 1 0 (fun l => by simpa using (hlam₀G l).symm) (by simpa using hlam₀h.symm)
  have hAC : ∑ l : Fin EF.q, (∑ a : Fin d, P.A i a * EF.C a l) * yv v l =
      ∑ a : Fin d, P.A i a * P.vert v a - ∑ a : Fin d, P.A i a * EF.c₀ a := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hCa : ∑ l, EF.C a l * yv v l = P.vert v a - EF.c₀ a := by linarith [hyC v a]
    have hmul : ∑ l, P.A i a * EF.C a l * yv v l = P.A i a * ∑ l, EF.C a l * yv v l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hmul, hCa]; ring
  have hsum : ∑ s : Fin r, (lam i s + δ i * lam₀ s) * (EF.h s - ∑ l, EF.G s l * yv v l) =
      (∑ s, lam i s * (EF.h s - ∑ l, EF.G s l * yv v l)) +
      δ i * ∑ s, lam₀ s * (EF.h s - ∑ l, EF.G s l * yv v l) := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun s _ => by ring
  rw [hsum, hpart1, hpart0, hAC]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, mul_one, slackMatrix]
  ring

theorem nonnegRank_le_xc :
    ∀ {d I V : ℕ} (P : PolytopeRep d I V),
      ((∃ v₁ v₂ : Fin V, P.vert v₁ ≠ P.vert v₂) ∨ (∀ i, ∃ v, slackMatrix P i v = 0)) →
      nonnegRank (slackMatrix P) ≤ xc P := by
  intro d I V P hhyp
  obtain ⟨EF⟩ := exists_extendedFormulation P
  rcases hhyp with hv | htight
  · exact nonnegRank_le_of_fact (Classical.choice (nonnegFact_of_ef_of_two_verts P EF hv))
  · by_cases hv : ∃ v₁ v₂ : Fin V, P.vert v₁ ≠ P.vert v₂
    · exact nonnegRank_le_of_fact (Classical.choice (nonnegFact_of_ef_of_two_verts P EF hv))
    · push Not at hv
      have hzero : NonnegFact (slackMatrix P) 0 :=
        ⟨Fin.elim0, Fin.elim0, fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun i v => by
          obtain ⟨v₀, hv₀⟩ := htight i
          have hveq : P.vert v = P.vert v₀ := hv v v₀
          simpa [slackMatrix, hveq] using hv₀.symm⟩
      exact (nonnegRank_le_of_fact hzero).trans (Nat.zero_le _)

/-- True geometric Yannakakis theorem: `xc P = rk_+(slackMatrix P)` whenever `P` has `≥ 2` distinct vertices or tight rows. -/
theorem yannakakis_xc_eq_nonnegRank :
    ∀ {d I V : ℕ} (P : PolytopeRep d I V),
      ((∃ v₁ v₂ : Fin V, P.vert v₁ ≠ P.vert v₂) ∨ (∀ i, ∃ v, slackMatrix P i v = 0)) →
      xc P = nonnegRank (slackMatrix P) :=
  fun P hhyp => le_antisymm (xc_le_nonnegRank P) (nonnegRank_le_xc P hhyp)

/-- Dimension-parameterized cast for `PolytopeRep` preserving `xc`. -/
def PolytopeRep.cast {d d' I I' V V' : ℕ} (hd : d = d') (hI : I = I') (hV : V = V')
    (P : PolytopeRep d I V) : PolytopeRep d' I' V' := by
  subst hd; subst hI; subst hV; exact P

lemma xc_cast {d d' I I' V V' : ℕ} (hd : d = d') (hI : I = I') (hV : V = V')
    (P : PolytopeRep d I V) : xc (P.cast hd hI hV) = xc P := by
  subst hd; subst hI; subst hV; rfl

/-- Cartesian product `P × Q` of two `PolytopeRep`s. -/
def PolytopeRep.prod {d₁ I₁ V₁ d₂ I₂ V₂ : ℕ}
    (P : PolytopeRep d₁ I₁ V₁) (Q : PolytopeRep d₂ I₂ V₂) :
    PolytopeRep (d₁ + d₂) (I₁ + I₂) (V₁ * V₂) where
  A i j := (finSumFinEquiv.symm i).elim
    (fun i₁ => (finSumFinEquiv.symm j).elim (fun j₁ => P.A i₁ j₁) (fun _ => 0))
    (fun i₂ => (finSumFinEquiv.symm j).elim (fun _ => 0) (fun j₂ => Q.A i₂ j₂))
  b i := (finSumFinEquiv.symm i).elim P.b Q.b
  vert v j := (finSumFinEquiv.symm j).elim
    (fun j₁ => P.vert (finProdFinEquiv.symm v).1 j₁)
    (fun j₂ => Q.vert (finProdFinEquiv.symm v).2 j₂)
  nonempty_V := Nat.mul_pos P.nonempty_V Q.nonempty_V
  hset := by
    let s₁ : (Fin (d₁ + d₂) → ℝ) → (Fin d₁ → ℝ) := fun z j₁ => z (finSumFinEquiv (Sum.inl j₁))
    let s₂ : (Fin (d₁ + d₂) → ℝ) → (Fin d₂ → ℝ) := fun z j₂ => z (finSumFinEquiv (Sum.inr j₂))
    have hrow : ∀ i (z : Fin (d₁ + d₂) → ℝ),
        (∑ j, (finSumFinEquiv.symm i).elim
          (fun i₁ => (finSumFinEquiv.symm j).elim (fun j₁ => P.A i₁ j₁) (fun _ => 0))
          (fun i₂ => (finSumFinEquiv.symm j).elim (fun _ => 0) (fun j₂ => Q.A i₂ j₂)) * z j) =
        (finSumFinEquiv.symm i).elim (fun i₁ => ∑ j₁, P.A i₁ j₁ * s₁ z j₁)
          (fun i₂ => ∑ j₂, Q.A i₂ j₂ * s₂ z j₂) := fun i z => by
      cases finSumFinEquiv.symm i with
      | inl i₁ => simp only [Sum.elim_inl]; rw [sum_fin_add_mul]; simp [s₁]
      | inr i₂ => simp only [Sum.elim_inr]; rw [sum_fin_add_mul]; simp [s₂]
    refine Set.Subset.antisymm (fun z hz => ?_) (convexHull_min ?_ ?_)
    · have hz1 : s₁ z ∈ P.polySet := fun i₁ => by
        have h := hz (finSumFinEquiv (Sum.inl i₁))
        rw [hrow, Equiv.symm_apply_apply] at h; exact h
      have hz2 : s₂ z ∈ Q.polySet := fun i₂ => by
        have h := hz (finSumFinEquiv (Sum.inr i₂))
        rw [hrow, Equiv.symm_apply_apply] at h; exact h
      rcases (P.mem_polySet_iff_weights (s₁ z)).mp hz1 with ⟨lam, hlam0, hlam1, hz1_eq⟩
      rcases (Q.mem_polySet_iff_weights (s₂ z)).mp hz2 with ⟨mu, hmu0, hmu1, hz2_eq⟩
      let w : Fin (V₁ * V₂) → ℝ := fun v =>
        lam (finProdFinEquiv.symm v).1 * mu (finProdFinEquiv.symm v).2
      have hw1 : ∑ v : Fin (V₁ * V₂), w v = 1 := by
        dsimp only [w]
        rw [sum_fin_mul_prod (fun v₁ v₂ => lam v₁ * mu v₂), ← Finset.sum_mul_sum,
          hlam1, hmu1, mul_one]
      have hwz : ∑ v : Fin (V₁ * V₂), w v • (fun j => (finSumFinEquiv.symm j).elim
          (fun j₁ => P.vert (finProdFinEquiv.symm v).1 j₁)
          (fun j₂ => Q.vert (finProdFinEquiv.symm v).2 j₂)) = z := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        dsimp only [w]
        rw [sum_fin_mul_prod (fun v₁ v₂ => (lam v₁ * mu v₂) * (finSumFinEquiv.symm j).elim
          (fun j₁ => P.vert v₁ j₁) (fun j₂ => Q.vert v₂ j₂))]
        rcases hcase : finSumFinEquiv.symm j with j₁ | j₂
        · have hj : finSumFinEquiv (Sum.inl j₁) = j := by rw [← hcase]; simp
          have hcalc : ∑ x : Fin V₁, ∑ y : Fin V₂, (lam x * mu y) * P.vert x j₁ =
              (∑ x : Fin V₁, lam x * P.vert x j₁) * ∑ y : Fin V₂, mu y := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
          dsimp only [s₁] at hz1_eq
          simp only [Sum.elim_inl]
          rw [hcalc, hmu1, mul_one, ← hz1_eq j₁, hj]
        · have hj : finSumFinEquiv (Sum.inr j₂) = j := by rw [← hcase]; simp
          have hcalc : ∑ x : Fin V₁, ∑ y : Fin V₂, (lam x * mu y) * Q.vert y j₂ =
              (∑ x : Fin V₁, lam x) * ∑ y : Fin V₂, mu y * Q.vert y j₂ := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
          dsimp only [s₂] at hz2_eq
          simp only [Sum.elim_inr]
          rw [hcalc, hlam1, one_mul, ← hz2_eq j₂, hj]
      exact mem_convexHull_of_exists_fintype w _ (fun _ => mul_nonneg (hlam0 _) (hmu0 _))
        hw1 (fun v => ⟨v, rfl⟩) hwz
    · rintro _ ⟨v, rfl⟩ i
      dsimp only; rw [hrow]
      cases finSumFinEquiv.symm i with
      | inl i₁ =>
        have hs1 : s₁ (fun j => (finSumFinEquiv.symm j).elim
            (fun j₁ => P.vert (finProdFinEquiv.symm v).1 j₁)
            (fun j₂ => Q.vert (finProdFinEquiv.symm v).2 j₂)) =
            P.vert (finProdFinEquiv.symm v).1 := by ext j₁; simp [s₁]
        rw [Sum.elim_inl, Sum.elim_inl, hs1]
        exact P.vert_mem _ i₁
      | inr i₂ =>
        have hs2 : s₂ (fun j => (finSumFinEquiv.symm j).elim
            (fun j₁ => P.vert (finProdFinEquiv.symm v).1 j₁)
            (fun j₂ => Q.vert (finProdFinEquiv.symm v).2 j₂)) =
            Q.vert (finProdFinEquiv.symm v).2 := by ext j₂; simp [s₂]
        rw [Sum.elim_inr, Sum.elim_inr, hs2]
        exact Q.vert_mem _ i₂
    · intro x hx y hy a b ha hb hab i
      have hlin : ∑ j, (finSumFinEquiv.symm i).elim
          (fun i₁ => (finSumFinEquiv.symm j).elim (fun j₁ => P.A i₁ j₁) (fun _ => 0))
          (fun i₂ => (finSumFinEquiv.symm j).elim (fun _ => 0) (fun j₂ => Q.A i₂ j₂)) *
          (a • x + b • y) j =
          a * ∑ j, (finSumFinEquiv.symm i).elim
            (fun i₁ => (finSumFinEquiv.symm j).elim (fun j₁ => P.A i₁ j₁) (fun _ => 0))
            (fun i₂ => (finSumFinEquiv.symm j).elim (fun _ => 0) (fun j₂ => Q.A i₂ j₂)) * x j +
          b * ∑ j, (finSumFinEquiv.symm i).elim
            (fun i₁ => (finSumFinEquiv.symm j).elim (fun j₁ => P.A i₁ j₁) (fun _ => 0))
            (fun i₂ => (finSumFinEquiv.symm j).elim (fun _ => 0) (fun j₂ => Q.A i₂ j₂)) * y j := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
      change _ ≤ (finSumFinEquiv.symm i).elim P.b Q.b
      rw [hlin]
      calc a * _ + b * _ ≤ a * (finSumFinEquiv.symm i).elim P.b Q.b +
          b * (finSumFinEquiv.symm i).elim P.b Q.b :=
            add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
        _ = (finSumFinEquiv.symm i).elim P.b Q.b := by rw [← add_mul, hab, one_mul]

lemma slackMatrix_prod_submatrix {d₁ I₁ V₁ d₂ I₂ V₂ : ℕ}
    (P : PolytopeRep d₁ I₁ V₁) (Q : PolytopeRep d₂ I₂ V₂) :
    (slackMatrix (P.prod Q)).submatrix finSumFinEquiv finProdFinEquiv =
      oneProduct (slackMatrix P) (slackMatrix Q) := by
  ext i ⟨v₁, v₂⟩
  rcases i with i₁ | i₂
  · dsimp only [Matrix.submatrix_apply, oneProduct_inl, slackMatrix, PolytopeRep.prod]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl]
    rw [sum_fin_add_mul]; simp
  · dsimp only [Matrix.submatrix_apply, oneProduct_inr, slackMatrix, PolytopeRep.prod]
    simp only [Equiv.symm_apply_apply, Sum.elim_inr]
    rw [sum_fin_add_mul]; simp

theorem xc_prod_eq_nonnegRank_oneProduct :
    ∀ {d₁ I₁ V₁ d₂ I₂ V₂ : ℕ} (P : PolytopeRep d₁ I₁ V₁) (Q : PolytopeRep d₂ I₂ V₂),
      ((∃ v₁ v₂ : Fin V₁, P.vert v₁ ≠ P.vert v₂) ∨ (∀ i, ∃ v, slackMatrix P i v = 0)) →
      ((∃ w₁ w₂ : Fin V₂, Q.vert w₁ ≠ Q.vert w₂) ∨ (∀ i, ∃ w, slackMatrix Q i w = 0)) →
      xc (P.prod Q) = nonnegRank (oneProduct (slackMatrix P) (slackMatrix Q)) := by
  intro d₁ I₁ V₁ d₂ I₂ V₂ P Q hP hQ
  have hPQ : (∃ p₁ p₂ : Fin (V₁ * V₂), (P.prod Q).vert p₁ ≠ (P.prod Q).vert p₂) ∨
      (∀ i, ∃ p, slackMatrix (P.prod Q) i p = 0) := by
    rcases hP with ⟨v₁, v₂, hv⟩ | hPt
    · left
      let w₀ : Fin V₂ := ⟨0, Q.nonempty_V⟩
      refine ⟨finProdFinEquiv (v₁, w₀), finProdFinEquiv (v₂, w₀), fun heq => hv ?_⟩
      ext j₁
      have h := congr_fun heq (finSumFinEquiv (Sum.inl j₁))
      dsimp only [PolytopeRep.prod] at h
      simp only [Equiv.symm_apply_apply, Sum.elim_inl] at h
      exact h
    · rcases hQ with ⟨w₁, w₂, hw⟩ | hQt
      · left
        let v₀ : Fin V₁ := ⟨0, P.nonempty_V⟩
        refine ⟨finProdFinEquiv (v₀, w₁), finProdFinEquiv (v₀, w₂), fun heq => hw ?_⟩
        ext j₂
        have h := congr_fun heq (finSumFinEquiv (Sum.inr j₂))
        dsimp only [PolytopeRep.prod] at h
        simp only [Equiv.symm_apply_apply, Sum.elim_inr] at h
        exact h
      · right
        intro i
        rcases hi : finSumFinEquiv.symm i with i₁ | i₂
        · obtain ⟨v, hv0⟩ := hPt i₁
          let w₀ : Fin V₂ := ⟨0, Q.nonempty_V⟩
          refine ⟨finProdFinEquiv (v, w₀), ?_⟩
          have hie : i = finSumFinEquiv (Sum.inl i₁) := by rw [← hi]; simp
          rw [hie]
          exact (congr_fun (congr_fun (slackMatrix_prod_submatrix P Q) (Sum.inl i₁)) (v, w₀)).trans hv0
        · obtain ⟨w, hw0⟩ := hQt i₂
          let v₀ : Fin V₁ := ⟨0, P.nonempty_V⟩
          refine ⟨finProdFinEquiv (v₀, w), ?_⟩
          have hie : i = finSumFinEquiv (Sum.inr i₂) := by rw [← hi]; simp
          rw [hie]
          exact (congr_fun (congr_fun (slackMatrix_prod_submatrix P Q) (Sum.inr i₂)) (v₀, w)).trans hw0
  rw [yannakakis_xc_eq_nonnegRank (P.prod Q) hPQ, ← slackMatrix_prod_submatrix P Q]
  exact (nonnegRank_equiv_congr (slackMatrix (P.prod Q)) finSumFinEquiv finProdFinEquiv).symm

end Yannakakis

/-! ## Section 4: Bottom-Up Wedge Transfer, Iterated Wedges, & Unit Interval `xc` -/

section WedgeAndInterval

/-- Bottom-up single cube-wedge matrix: duplicates columns of `S` across `Bool` and appends two
    nonnegative rows `(σ, 0)` and `(0, σ)`. -/
def wedgeMatrix {R C : Type*} (S : Matrix R C ℝ) (σ : C → ℝ) :
    Matrix (R ⊕ Bool) (C × Bool) ℝ :=
  fun i j => match i with
  | Sum.inl r => S r j.1
  | Sum.inr false => if j.2 then σ j.1 else 0
  | Sum.inr true => if j.2 then 0 else σ j.1

lemma wedgeMatrix_nonneg {R C : Type*} {S : Matrix R C ℝ} {σ : C → ℝ}
    (hS : ∀ r c, 0 ≤ S r c) (hσ : ∀ c, 0 ≤ σ c) :
    ∀ i j, 0 ≤ wedgeMatrix S σ i j := by
  rintro (r | b₁) ⟨c, b₂⟩
  · exact hS r c
  · cases b₁ <;> cases b₂ <;> simp [wedgeMatrix, hσ c]

private lemma nonnegRank_le_of_finset_cols {R C R' C' : Type*} {M : Matrix R C ℝ}
    {S : Matrix R' C' ℝ} {r : ℕ} (F : NonnegFact M r) (T : Finset (Fin r))
    (rowMap : R' → R) (colMap : C' → C)
    (hT : ∀ i j, ∑ k ∈ T, F.U k (rowMap i) * F.V k (colMap j) = S i j) :
    nonnegRank S ≤ T.card := by
  let e := T.equivFin
  refine nonnegRank_le_of_fact ⟨
    fun k i => F.U (e.symm k).1 (rowMap i),
    fun k j => F.V (e.symm k).1 (colMap j),
    fun k i => F.U_nonneg _ _, fun k j => F.V_nonneg _ _, fun i j => ?_⟩
  rw [← hT i j]
  exact Finset.sum_bij (fun k _ => (e.symm k).1) (fun k _ => (e.symm k).2)
    (fun _ _ _ _ h => e.symm.injective (Subtype.ext h))
    (fun x hx => ⟨e ⟨x, hx⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)

/-- Property (*) wedge-rank identity: adding one cube wedge increases `nonnegRank` by exactly `2`. -/
theorem rk_plus_wedgeMatrix_eq :
    ∀ {R C : Type*} [Fintype R] (S : Matrix R C ℝ) (σ : C → ℝ),
      (∀ r c, 0 ≤ S r c) → (∀ c, 0 ≤ σ c) → (∃ c₀, 0 < σ c₀) →
      (∀ r : R, ∃ c : C, S r c = 0 ∧ 0 < σ c) →
      nonnegRank (wedgeMatrix S σ) = nonnegRank S + 2 := by
  intro R C _ S σ hS hσ ⟨c₀, hc₀⟩ hstar
  apply le_antisymm
  · obtain ⟨F⟩ := exists_nonnegFact_of_nonneg S hS
    let e : Fin (nonnegRank S + 2) ≃ Fin (nonnegRank S) ⊕ Fin 2 := finSumFinEquiv.symm
    refine nonnegRank_le_of_fact ⟨
      fun k i => match e k, i with
        | Sum.inl k₀, Sum.inl r => F.U k₀ r
        | Sum.inl _, Sum.inr _ => 0
        | Sum.inr _, Sum.inl _ => 0
        | Sum.inr t, Sum.inr b => if (t == 0 && !b) || (t == 1 && b) then 1 else 0,
      fun k j => match e k with
        | Sum.inl k₀ => F.V k₀ j.1
        | Sum.inr t => if t = 0 then (if j.2 then σ j.1 else 0) else (if j.2 then 0 else σ j.1),
      ?_, ?_, ?_⟩
    · intro k i
      cases e k with
      | inl k₀ => cases i with | inl r => exact F.U_nonneg k₀ r | inr _ => exact le_refl 0
      | inr t => cases i with | inl _ => exact le_refl 0 | inr b => dsimp only; split_ifs <;> norm_num
    · intro k j
      cases e k with
      | inl k₀ => exact F.V_nonneg k₀ j.1
      | inr t => dsimp only; split_ifs <;> simp [hσ j.1]
    · intro i j
      have hsum := Fintype.sum_equiv e _ (fun s : Fin (nonnegRank S) ⊕ Fin 2 =>
        (match s, i with
          | Sum.inl k₀, Sum.inl r => F.U k₀ r
          | Sum.inl _, Sum.inr _ => 0
          | Sum.inr _, Sum.inl _ => 0
          | Sum.inr t, Sum.inr b => if (t == 0 && !b) || (t == 1 && b) then 1 else 0) *
        (match s with
          | Sum.inl k₀ => F.V k₀ j.1
          | Sum.inr t => if t = 0 then (if j.2 then σ j.1 else 0) else (if j.2 then 0 else σ j.1)))
        (fun _ => rfl)
      rw [hsum, Fintype.sum_sum_type, Fin.sum_univ_two]
      rcases i with r | b₁ <;> rcases j with ⟨c, b₂⟩
      · simp [wedgeMatrix, F.decomp]
      · cases b₁ <;> cases b₂ <;> simp [wedgeMatrix]
  · obtain ⟨F, hFmin⟩ := exists_minimal_nonnegFact (wedgeMatrix S σ) (wedgeMatrix_nonneg hS hσ)
    let Kpos : Finset (Fin (nonnegRank (wedgeMatrix S σ))) :=
      Finset.univ.filter fun k => 0 < F.U k (Sum.inr false)
    let Kneg : Finset (Fin (nonnegRank (wedgeMatrix S σ))) :=
      Finset.univ.filter fun k => 0 < F.U k (Sum.inr true)
    have hV_zero : ∀ b₁ : Bool, ∀ k, 0 < F.U k (Sum.inr b₁) → ∀ c, F.V k (c, b₁) = 0 := by
      intro b₁ k hUk c
      have hsum0 : ∑ t, F.U t (Sum.inr b₁) * F.V t (c, b₁) = 0 := by
        cases b₁
        · simpa [wedgeMatrix] using F.decomp (Sum.inr false) (c, false)
        · simpa [wedgeMatrix] using F.decomp (Sum.inr true) (c, true)
      have hterm0 : F.U k (Sum.inr b₁) * F.V k (c, b₁) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
          mul_nonneg (F.U_nonneg t _) (F.V_nonneg t _)).mp hsum0 k (Finset.mem_univ k)
      exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hUk)
    have hdisj : Disjoint Kpos Kneg := Finset.disjoint_left.mpr fun k hkp hkn => by
      obtain ⟨⟨c, b⟩, hVb⟩ := (hFmin k).2
      cases b
      · have hz := hV_zero false k (Finset.mem_filter.mp hkp).2 c; linarith
      · have hz := hV_zero true k (Finset.mem_filter.mp hkn).2 c; linarith
    have hcard_ge1 : ∀ b₁ : Bool, 1 ≤ (Finset.univ.filter fun k => 0 < F.U k (Sum.inr b₁)).card := by
      intro b₁
      have hgt : 0 < ∑ t, F.U t (Sum.inr b₁) * F.V t (c₀, !b₁) := by
        cases b₁
        · simpa [wedgeMatrix] using (F.decomp (Sum.inr false) (c₀, true)).symm ▸ hc₀
        · simpa [wedgeMatrix] using (F.decomp (Sum.inr true) (c₀, false)).symm ▸ hc₀
      by_contra hno
      have hcard0 : (Finset.univ.filter fun k => 0 < F.U k (Sum.inr b₁)).card = 0 := by omega
      have hzero : ∀ t, F.U t (Sum.inr b₁) = 0 := fun t => by
        by_contra hne
        have hpos : 0 < F.U t (Sum.inr b₁) := lt_of_le_of_ne (F.U_nonneg t _) (Ne.symm hne)
        have ht : t ∈ Finset.univ.filter fun k => 0 < F.U k (Sum.inr b₁) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpos⟩
        rw [Finset.card_eq_zero.mp hcard0] at ht
        exact Finset.notMem_empty t ht
      simp [hzero] at hgt
    have hpos_ne : 1 ≤ Kpos.card := hcard_ge1 false
    have hneg_ne : 1 ≤ Kneg.card := hcard_ge1 true
    have hKpos_le : Kpos.card ≤ nonnegRank (wedgeMatrix S σ) := by simpa using Finset.card_le_univ Kpos
    have hKneg_le : Kneg.card ≤ nonnegRank (wedgeMatrix S σ) := by simpa using Finset.card_le_univ Kneg
    by_cases h2p : 2 ≤ Kpos.card
    · let T := Finset.univ \ Kpos
      have hT : ∀ r c, ∑ k ∈ T, F.U k (Sum.inl r) * F.V k (c, false) = S r c := fun r c => by
        have hsplit := Finset.sum_sdiff (Finset.subset_univ Kpos)
          (f := fun k => F.U k (Sum.inl r) * F.V k (c, false))
        have hK0 : ∑ k ∈ Kpos, F.U k (Sum.inl r) * F.V k (c, false) = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [hV_zero false k (Finset.mem_filter.mp hk).2 c, mul_zero]
        rw [hK0, add_zero] at hsplit
        simpa [T, wedgeMatrix] using hsplit.trans (F.decomp (Sum.inl r) (c, false))
      have hle := nonnegRank_le_of_finset_cols F T Sum.inl (fun c => (c, false)) hT
      have hcard : T.card = nonnegRank (wedgeMatrix S σ) - Kpos.card := by
        simpa [T] using Finset.card_sdiff_of_subset (Finset.subset_univ Kpos)
      omega
    · by_cases h2n : 2 ≤ Kneg.card
      · let T := Finset.univ \ Kneg
        have hT : ∀ r c, ∑ k ∈ T, F.U k (Sum.inl r) * F.V k (c, true) = S r c := fun r c => by
          have hsplit := Finset.sum_sdiff (Finset.subset_univ Kneg)
            (f := fun k => F.U k (Sum.inl r) * F.V k (c, true))
          have hK0 : ∑ k ∈ Kneg, F.U k (Sum.inl r) * F.V k (c, true) = 0 :=
            Finset.sum_eq_zero fun k hk => by rw [hV_zero true k (Finset.mem_filter.mp hk).2 c, mul_zero]
          rw [hK0, add_zero] at hsplit
          simpa [T, wedgeMatrix] using hsplit.trans (F.decomp (Sum.inl r) (c, true))
        have hle := nonnegRank_le_of_finset_cols F T Sum.inl (fun c => (c, true)) hT
        have hcard : T.card = nonnegRank (wedgeMatrix S σ) - Kneg.card := by
          simpa [T] using Finset.card_sdiff_of_subset (Finset.subset_univ Kneg)
        omega
      · have hkp1 : Kpos.card = 1 := by omega
        obtain ⟨kpos, hkpos_eq⟩ := Finset.card_eq_one.mp hkp1
        have hUpos_zero : ∀ k, k ≠ kpos → F.U k (Sum.inr false) = 0 := fun k hne => by
          by_contra hnz
          have hpos : 0 < F.U k (Sum.inr false) := lt_of_le_of_ne (F.U_nonneg k _) (Ne.symm hnz)
          have hk : k ∈ Kpos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩
          rw [hkpos_eq, Finset.mem_singleton] at hk; exact hne hk
        have hVkpos_pos : ∀ c, 0 < σ c → 0 < F.V kpos (c, true) := fun c hσc => by
          have hsum : F.U kpos (Sum.inr false) * F.V kpos (c, true) = σ c := by
            have hdecomp : ∑ k, F.U k (Sum.inr false) * F.V k (c, true) = σ c := by
              simpa [wedgeMatrix] using F.decomp (Sum.inr false) (c, true)
            rw [← hdecomp, Finset.sum_eq_single kpos
              (fun k _ hne => by rw [hUpos_zero k hne, zero_mul])
              (fun h => False.elim (h (Finset.mem_univ kpos)))]
          have hprod : 0 < F.U kpos (Sum.inr false) * F.V kpos (c, true) := hsum.symm ▸ hσc
          have hVne : F.V kpos (c, true) ≠ 0 := fun hv => by rw [hv, mul_zero] at hprod; exact lt_irrefl 0 hprod
          exact lt_of_le_of_ne (F.V_nonneg kpos _) (Ne.symm hVne)
        have hUkpos_row0 : ∀ r : R, F.U kpos (Sum.inl r) = 0 := fun r => by
          obtain ⟨c, hSrc, hσc⟩ := hstar r
          have hsum0 : ∑ k, F.U k (Sum.inl r) * F.V k (c, true) = 0 := by
            simpa [wedgeMatrix, hSrc] using F.decomp (Sum.inl r) (c, true)
          have hterm0 : F.U kpos (Sum.inl r) * F.V kpos (c, true) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
              mul_nonneg (F.U_nonneg k _) (F.V_nonneg k _)).mp hsum0 kpos (Finset.mem_univ kpos)
          exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt (hVkpos_pos c hσc))
        let T := Finset.univ \ (Kpos ∪ Kneg)
        have hT : ∀ r c, ∑ k ∈ T, F.U k (Sum.inl r) * F.V k (c, true) = S r c := fun r c => by
          have hsplit := Finset.sum_sdiff (Finset.subset_univ (Kpos ∪ Kneg))
            (f := fun k => F.U k (Sum.inl r) * F.V k (c, true))
          have hK0 : ∑ k ∈ Kpos ∪ Kneg, F.U k (Sum.inl r) * F.V k (c, true) = 0 :=
            Finset.sum_eq_zero fun k hk => by
              rcases Finset.mem_union.mp hk with hkp | hkn
              · rw [hkpos_eq, Finset.mem_singleton] at hkp; rw [hkp, hUkpos_row0 r, zero_mul]
              · rw [hV_zero true k (Finset.mem_filter.mp hkn).2 c, mul_zero]
          rw [hK0, add_zero] at hsplit
          simpa [T, wedgeMatrix] using hsplit.trans (F.decomp (Sum.inl r) (c, true))
        have hle := nonnegRank_le_of_finset_cols F T Sum.inl (fun c => (c, true)) hT
        have hcard : T.card = nonnegRank (wedgeMatrix S σ) - (Kpos ∪ Kneg).card := by
          simpa [T] using Finset.card_sdiff_of_subset (Finset.subset_univ (Kpos ∪ Kneg))
        have hunion : (Kpos ∪ Kneg).card = Kpos.card + Kneg.card := Finset.card_union_of_disjoint hdisj
        have hle_univ : (Kpos ∪ Kneg).card ≤ nonnegRank (wedgeMatrix S σ) := by
          simpa using Finset.card_le_univ (Kpos ∪ Kneg)
        omega

/-- Simultaneous `k`-fold bottom-up cube wedge of `S` with nonnegative slack vectors `σ t`. -/
def iterWedgeMatrix {R C : Type*} {k : ℕ} (S : Matrix R C ℝ) (σ : Fin k → C → ℝ) :
    Matrix (R ⊕ (Fin k × Bool)) (C × (Fin k → Bool)) ℝ :=
  fun i j => match i with
  | Sum.inl r => S r j.1
  | Sum.inr (t, false) => if j.2 t then σ t j.1 else 0
  | Sum.inr (t, true) => if j.2 t then 0 else σ t j.1

lemma iterWedgeMatrix_nonneg {R C : Type*} {k : ℕ} {S : Matrix R C ℝ} {σ : Fin k → C → ℝ}
    (hS : ∀ r c, 0 ≤ S r c) (hσ : ∀ t c, 0 ≤ σ t c) :
    ∀ i j, 0 ≤ iterWedgeMatrix S σ i j := by
  rintro (r | ⟨t, b⟩) ⟨c, f⟩
  · exact hS r c
  · cases b <;> dsimp only [iterWedgeMatrix] <;> split_ifs <;> simp [hσ t c]

/-- Iterated Property (*) rank identity: `k` cube wedges increase `nonnegRank` by `2 * k`. -/
theorem rk_plus_iterWedgeMatrix_eq :
    ∀ (k : ℕ) {R C : Type*} [Fintype R] (S : Matrix R C ℝ) (σ : Fin k → C → ℝ),
      (∀ r c, 0 ≤ S r c) → (∀ t c, 0 ≤ σ t c) →
      (∀ t : Fin k, ∃ c₀, 0 < σ t c₀) →
      (∀ t : Fin k, ∀ r : R, ∃ c : C, S r c = 0 ∧ 0 < σ t c) →
      nonnegRank (iterWedgeMatrix S σ) = nonnegRank S + 2 * k := by
  intro k
  induction k with
  | zero =>
    intro R C _ S σ _ _ _ _
    let eR : R ⊕ (Fin 0 × Bool) ≃ R :=
      { toFun := Sum.elim id (fun p => p.1.elim0), invFun := Sum.inl,
        left_inv := fun x => match x with | Sum.inl _ => rfl | Sum.inr p => p.1.elim0,
        right_inv := fun _ => rfl }
    let eC : C × (Fin 0 → Bool) ≃ C :=
      { toFun := fun p => p.1, invFun := fun c => (c, Fin.elim0),
        left_inv := fun ⟨c, f⟩ => Prod.ext rfl (funext fun t => t.elim0),
        right_inv := fun _ => rfl }
    have hsub : S.submatrix eR eC = iterWedgeMatrix S σ := by
      ext (r | ⟨t, _⟩) ⟨c, _⟩; rfl; exact t.elim0
    rw [← hsub, nonnegRank_equiv_congr, Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    intro R C _ S σ hS hσ hσ_pos hstar
    let S' := iterWedgeMatrix S (fun t : Fin k => σ t.succ)
    let σ' : C × (Fin k → Bool) → ℝ := fun p => σ 0 p.1
    let eR : (R ⊕ (Fin k × Bool)) ⊕ Bool ≃ R ⊕ (Fin (k + 1) × Bool) :=
      { toFun := fun x => match x with
          | Sum.inl (Sum.inl r) => Sum.inl r
          | Sum.inl (Sum.inr (t, b)) => Sum.inr (t.succ, b)
          | Sum.inr b => Sum.inr (0, b)
        invFun := fun y => match y with
          | Sum.inl r => Sum.inl (Sum.inl r)
          | Sum.inr (t, b) => Fin.cases (Sum.inr b) (fun t' => Sum.inl (Sum.inr (t', b))) t
        left_inv := fun x => by rcases x with (r | ⟨t, b⟩) | b <;> rfl
        right_inv := fun y => by
          rcases y with r | ⟨t, b⟩; rfl; exact Fin.cases rfl (fun _ => rfl) t }
    let eC : (C × (Fin k → Bool)) × Bool ≃ C × (Fin (k + 1) → Bool) :=
      { toFun := fun p => (p.1.1, Fin.cons p.2 p.1.2)
        invFun := fun q => ((q.1, fun t => q.2 t.succ), q.2 0)
        left_inv := fun ⟨⟨c, f⟩, b⟩ => Prod.ext (Prod.ext rfl (funext fun t => by simp)) rfl
        right_inv := fun ⟨c, g⟩ => Prod.ext rfl (funext fun t => Fin.cases rfl (fun _ => rfl) t) }
    have hsub : (iterWedgeMatrix S σ).submatrix eR eC = wedgeMatrix S' σ' := by
      ext i ⟨⟨c, f⟩, b⟩
      rcases i with (r | ⟨t, b₁⟩) | b₁
      · rfl
      · cases b₁ <;> simp [eR, eC, wedgeMatrix, iterWedgeMatrix, S']
      · cases b₁ <;> simp [eR, eC, wedgeMatrix, iterWedgeMatrix, σ']
    have ih_eq := ih S (fun t => σ t.succ) hS (fun t => hσ t.succ)
      (fun t => hσ_pos t.succ) (fun t => hstar t.succ)
    have hstep := rk_plus_wedgeMatrix_eq S' σ'
      (iterWedgeMatrix_nonneg hS (fun t => hσ t.succ)) (fun p => hσ 0 p.1)
      (by obtain ⟨c₀, hc₀⟩ := hσ_pos 0; exact ⟨(c₀, fun _ => false), hc₀⟩)
      (fun r' => by
        rcases r' with r | ⟨t, b⟩
        · obtain ⟨c, hSrc, hσ0c⟩ := hstar 0 r; exact ⟨(c, fun _ => false), hSrc, hσ0c⟩
        · obtain ⟨c₀, hc₀⟩ := hσ_pos 0
          refine ⟨(c₀, fun _ => b), ?_, hc₀⟩; cases b <;> simp [S', iterWedgeMatrix])
    rw [← nonnegRank_equiv_congr (iterWedgeMatrix S σ) eR eC, hsub, hstep, ih_eq]
    omega

/-- Property (*) rank identity across 1-products of iterated cube-wedged matrices. -/
theorem rk_plus_oneProduct_iterWedgeMatrix_eq :
    ∀ {k₁ k₂ : ℕ} {R₁ C₁ R₂ C₂ : Type*} [Fintype R₁] [Fintype R₂] [Nonempty C₁] [Nonempty C₂]
      (S₁ : Matrix R₁ C₁ ℝ) (S₂ : Matrix R₂ C₂ ℝ) (σ₁ : Fin k₁ → C₁ → ℝ) (σ₂ : Fin k₂ → C₂ → ℝ),
      (∀ r c, 0 ≤ S₁ r c) → (∀ r c, 0 ≤ S₂ r c) →
      (∀ t c, 0 ≤ σ₁ t c) → (∀ t c, 0 ≤ σ₂ t c) →
      (∀ t, ∃ c, 0 < σ₁ t c) → (∀ t, ∃ c, 0 < σ₂ t c) →
      (∀ r, ∃ c, S₁ r c = 0) → (∀ r, ∃ c, S₂ r c = 0) →
      (∀ t r, ∃ c, S₁ r c = 0 ∧ 0 < σ₁ t c) → (∀ t r, ∃ c, S₂ r c = 0 ∧ 0 < σ₂ t c) →
      nonnegRank (oneProduct (iterWedgeMatrix S₁ σ₁) (iterWedgeMatrix S₂ σ₂)) =
        nonnegRank (oneProduct S₁ S₂) + 2 * k₁ + 2 * k₂ := by
  intro k₁ k₂ R₁ C₁ R₂ C₂ _ _ _ _ S₁ S₂ σ₁ σ₂ hS₁ hS₂ hσ₁ hσ₂ hp₁ hp₂ ht₁ ht₂ hs₁ hs₂
  let σ_sum : Fin (k₁ + k₂) → C₁ × C₂ → ℝ :=
    fun t p => (finSumFinEquiv.symm t).elim (fun t₁ => σ₁ t₁ p.1) (fun t₂ => σ₂ t₂ p.2)
  let eR : (R₁ ⊕ R₂) ⊕ (Fin (k₁ + k₂) × Bool) ≃
      (R₁ ⊕ (Fin k₁ × Bool)) ⊕ (R₂ ⊕ (Fin k₂ × Bool)) :=
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl r₁) => Sum.inl (Sum.inl r₁)
        | Sum.inl (Sum.inr r₂) => Sum.inr (Sum.inl r₂)
        | Sum.inr (t, b) => (finSumFinEquiv.symm t).elim
            (fun t₁ => Sum.inl (Sum.inr (t₁, b))) (fun t₂ => Sum.inr (Sum.inr (t₂, b)))
      invFun := fun y => match y with
        | Sum.inl (Sum.inl r₁) => Sum.inl (Sum.inl r₁)
        | Sum.inl (Sum.inr (t₁, b)) => Sum.inr (finSumFinEquiv (Sum.inl t₁), b)
        | Sum.inr (Sum.inl r₂) => Sum.inl (Sum.inr r₂)
        | Sum.inr (Sum.inr (t₂, b)) => Sum.inr (finSumFinEquiv (Sum.inr t₂), b)
      left_inv := fun x => by
        rcases x with (r₁ | r₂) | ⟨t, b⟩
        · rfl
        · rfl
        · cases ht : finSumFinEquiv.symm t with
          | inl t₁ => have hte : finSumFinEquiv (Sum.inl t₁) = t := by rw [← ht]; simp
                      dsimp only; rw [ht]; simp [hte]
          | inr t₂ => have hte : finSumFinEquiv (Sum.inr t₂) = t := by rw [← ht]; simp
                      dsimp only; rw [ht]; simp [hte]
      right_inv := fun y => by rcases y with (r₁ | ⟨t₁, b⟩) | (r₂ | ⟨t₂, b⟩) <;> simp }
  let eC : (C₁ × C₂) × (Fin (k₁ + k₂) → Bool) ≃
      (C₁ × (Fin k₁ → Bool)) × (C₂ × (Fin k₂ → Bool)) :=
    { toFun := fun p =>
        ((p.1.1, fun t₁ => p.2 (finSumFinEquiv (Sum.inl t₁))),
         (p.1.2, fun t₂ => p.2 (finSumFinEquiv (Sum.inr t₂))))
      invFun := fun q => ((q.1.1, q.2.1), fun t => (finSumFinEquiv.symm t).elim q.1.2 q.2.2)
      left_inv := fun ⟨⟨c₁, c₂⟩, f⟩ => Prod.ext rfl (funext fun t => by
        dsimp only
        cases ht : finSumFinEquiv.symm t with
        | inl t₁ =>
          have hte : finSumFinEquiv (Sum.inl t₁) = t := by rw [← ht]; simp
          simp only [Sum.elim_inl]; exact congrArg f hte
        | inr t₂ =>
          have hte : finSumFinEquiv (Sum.inr t₂) = t := by rw [← ht]; simp
          simp only [Sum.elim_inr]; exact congrArg f hte)
      right_inv := fun ⟨⟨c₁, f₁⟩, ⟨c₂, f₂⟩⟩ => Prod.ext
        (Prod.ext rfl (funext fun _ => by simp)) (Prod.ext rfl (funext fun _ => by simp)) }
  have hsub : (oneProduct (iterWedgeMatrix S₁ σ₁) (iterWedgeMatrix S₂ σ₂)).submatrix eR eC =
      iterWedgeMatrix (oneProduct S₁ S₂) σ_sum := by
    ext i ⟨⟨c₁, c₂⟩, f⟩
    rcases i with (r₁ | r₂) | ⟨t, b⟩
    · rfl
    · rfl
    · cases ht : finSumFinEquiv.symm t with
      | inl t₁ =>
        have hte : Fin.castAdd k₂ t₁ = t := by
          simpa [finSumFinEquiv] using (by rw [← ht]; simp : finSumFinEquiv (Sum.inl t₁) = t)
        cases b <;> (rw [Matrix.submatrix_apply]; simp [eR, eC, oneProduct, iterWedgeMatrix, σ_sum, ht, hte])
      | inr t₂ =>
        have hte : Fin.natAdd k₁ t₂ = t := by
          simpa [finSumFinEquiv] using (by rw [← ht]; simp : finSumFinEquiv (Sum.inr t₂) = t)
        cases b <;> (rw [Matrix.submatrix_apply]; simp [eR, eC, oneProduct, iterWedgeMatrix, σ_sum, ht, hte])
  have hrk := rk_plus_iterWedgeMatrix_eq (k₁ + k₂) (oneProduct S₁ S₂) σ_sum
    (oneProduct_nonneg hS₁ hS₂)
    (fun t ⟨c₁, c₂⟩ => by dsimp only [σ_sum]; cases finSumFinEquiv.symm t <;> [exact hσ₁ _ _; exact hσ₂ _ _])
    (fun t => by
      cases ht : finSumFinEquiv.symm t with
      | inl t₁ => obtain ⟨c₁, hc₁⟩ := hp₁ t₁; exact ⟨(c₁, Classical.arbitrary C₂), by simp [σ_sum, ht, hc₁]⟩
      | inr t₂ => obtain ⟨c₂, hc₂⟩ := hp₂ t₂; exact ⟨(Classical.arbitrary C₁, c₂), by simp [σ_sum, ht, hc₂]⟩)
    (fun t r => by
      cases ht : finSumFinEquiv.symm t with
      | inl t₁ =>
        rcases r with r₁ | r₂
        · obtain ⟨c₁, h0, hpos⟩ := hs₁ t₁ r₁; exact ⟨(c₁, Classical.arbitrary C₂), h0, by simp [σ_sum, ht, hpos]⟩
        · obtain ⟨c₁, hpos⟩ := hp₁ t₁; obtain ⟨c₂, h0⟩ := ht₂ r₂; exact ⟨(c₁, c₂), h0, by simp [σ_sum, ht, hpos]⟩
      | inr t₂ =>
        rcases r with r₁ | r₂
        · obtain ⟨c₂, hpos⟩ := hp₂ t₂; obtain ⟨c₁, h0⟩ := ht₁ r₁; exact ⟨(c₁, c₂), h0, by simp [σ_sum, ht, hpos]⟩
        · obtain ⟨c₂, h0, hpos⟩ := hs₂ t₂ r₂; exact ⟨(Classical.arbitrary C₁, c₂), h0, by simp [σ_sum, ht, hpos]⟩)
  rw [← nonnegRank_equiv_congr _ eR eC, hsub, hrk]
  omega

/-- Standard `[0, 1]` interval polytope (`-x_0 ≤ 0`, `x_0 ≤ 1`, vertices `0` and `1`). -/
def unitIntervalRep : PolytopeRep 1 2 2 where
  A i _ := if i = 0 then -1 else 1
  b i := if i = 0 then 0 else 1
  vert v _ := if v = 0 then 0 else 1
  nonempty_V := by norm_num
  hset := by
    ext x; constructor
    · intro hx
      have hx0 : 0 ≤ x 0 := by simpa using hx 0
      have hx1 : x 0 ≤ 1 := by simpa using hx 1
      let w : Fin 2 → ℝ := fun v => if v = 0 then 1 - x 0 else x 0
      have hw0 : ∀ v, 0 ≤ w v := fun v => by fin_cases v <;> simp [w] <;> linarith
      have hw1 : ∑ v : Fin 2, w v = 1 := by rw [Fin.sum_univ_two]; simp [w]
      have hcomb : ∑ v : Fin 2, w v • (fun _ : Fin 1 => if v = 0 then (0 : ℝ) else 1) = x := by
        ext j; fin_cases j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, w]; norm_num
      exact mem_convexHull_of_exists_fintype w _ hw0 hw1 (fun v => ⟨v, rfl⟩) hcomb
    · intro hx; refine convexHull_min ?_ ?_ hx
      · rintro _ ⟨v, rfl⟩ i; fin_cases v <;> fin_cases i <;> simp
      · intro a ha b hb u v hu hv huv i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one] at ha hb ⊢
        calc (if i = 0 then (-1 : ℝ) else 1) * (u * a 0 + v * b 0)
            = u * ((if i = 0 then (-1 : ℝ) else 1) * a 0) + v * ((if i = 0 then (-1 : ℝ) else 1) * b 0) := by ring
          _ ≤ u * (if i = 0 then (0 : ℝ) else 1) + v * (if i = 0 then 0 else 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (ha i) hu) (mul_le_mul_of_nonneg_left (hb i) hv)
          _ = (if i = 0 then (0 : ℝ) else 1) := by rw [← add_mul, huv, one_mul]

lemma unitIntervalRep_01 : ∀ v j, unitIntervalRep.vert v j = 0 ∨ unitIntervalRep.vert v j = 1 := fun v _ => by
  fin_cases v <;> simp [unitIntervalRep]

lemma unitIntervalRep_tight : ∀ i, ∃ v, slackMatrix unitIntervalRep i v = 0 := fun i => by
  fin_cases i <;> [exact ⟨0, by simp [slackMatrix, unitIntervalRep]⟩; exact ⟨1, by simp [slackMatrix, unitIntervalRep]⟩]

lemma slackMatrix_cast {d d' I I' V V' : ℕ} (hd : d = d') (hI : I = I') (hV : V = V')
    (P : PolytopeRep d I V) :
    slackMatrix (P.cast hd hI hV) =
      (slackMatrix P).submatrix (Fin.cast hI.symm) (Fin.cast hV.symm) := by
  subst hd; subst hI; subst hV; rfl

lemma oneProduct_submatrix {R₁ C₁ R₂ C₂ R₁' C₁' R₂' C₂' : Type*}
    (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ)
    (fR : R₁' → R₁) (fC : C₁' → C₁) (gR : R₂' → R₂) (gC : C₂' → C₂) :
    oneProduct (A.submatrix fR fC) (B.submatrix gR gC) =
      (oneProduct A B).submatrix (Sum.map fR gR) (Prod.map fC gC) := by
  ext (r₁ | r₂) ⟨c₁, c₂⟩ <;> rfl

lemma nonnegRank_oneProduct_unitInterval_right {R C : Type*} [Fintype R] [Nonempty C]
    (S : Matrix R C ℝ) (hS : ∀ r c, 0 ≤ S r c) (htight : ∀ r, ∃ c, S r c = 0) :
    nonnegRank (oneProduct S (slackMatrix unitIntervalRep)) = nonnegRank S + 2 := by
  let bFin : Bool ≃ Fin 2 :=
    { toFun := fun b => if b then 1 else 0, invFun := fun t => decide (t = 1),
      left_inv := fun b => by cases b <;> rfl, right_inv := fun t => by fin_cases t <;> rfl }
  let eR : R ⊕ Bool ≃ R ⊕ Fin 2 := Equiv.sumCongr (Equiv.refl _) bFin
  let eC : C × Bool ≃ C × Fin 2 := Equiv.prodCongr (Equiv.refl _) bFin
  have hsub : (oneProduct S (slackMatrix unitIntervalRep)).submatrix eR eC =
      wedgeMatrix S (fun _ => 1) := by
    ext (r | b₁) ⟨c, b₂⟩
    · rfl
    · cases b₁ <;> cases b₂ <;>
        (rw [Matrix.submatrix_apply]; simp [eR, eC, bFin, oneProduct, wedgeMatrix, slackMatrix, unitIntervalRep])
  rw [← nonnegRank_equiv_congr _ eR eC, hsub]
  exact rk_plus_wedgeMatrix_eq S (fun _ => 1) hS (fun _ => zero_le_one)
    ⟨Classical.arbitrary C, zero_lt_one⟩ (fun r => let ⟨c, hc⟩ := htight r; ⟨c, hc, zero_lt_one⟩)

/-- Unconditional `+2` identity: `xc (P × [0,1]) = xc P + 2` for every tight `PolytopeRep`. -/
theorem xc_prod_unitInterval :
    ∀ {d I V : ℕ} (P : PolytopeRep d I V), (∀ i, ∃ v, slackMatrix P i v = 0) →
      xc (P.prod unitIntervalRep) = xc P + 2 := by
  intro d I V P htight
  have : Nonempty (Fin V) := ⟨⟨0, P.nonempty_V⟩⟩
  rw [xc_prod_eq_nonnegRank_oneProduct P unitIntervalRep (Or.inr htight) (Or.inr unitIntervalRep_tight),
    yannakakis_xc_eq_nonnegRank P (Or.inr htight)]
  exact nonnegRank_oneProduct_unitInterval_right (slackMatrix P) (slackMatrix_nonneg P) htight

/-- Product `P × [0,1]^k` formed by `k` applications of `unitIntervalRep`. -/
def unitCubeProd {d I V : ℕ} (P : PolytopeRep d I V) :
    (k : ℕ) → PolytopeRep (d + k) (I + 2 * k) (V * 2 ^ k)
  | 0 => P.cast (by omega) (by omega) (by omega)
  | k + 1 => ((unitCubeProd P k).prod unitIntervalRep).cast (by omega) (by omega)
      (by rw [Nat.pow_succ, ← Nat.mul_assoc])

private lemma tight_cast {d d' I I' V V' : ℕ} (hd : d = d') (hI : I = I') (hV : V = V')
    (P : PolytopeRep d I V) (ht : ∀ i, ∃ v, slackMatrix P i v = 0) :
    ∀ i, ∃ v, slackMatrix (P.cast hd hI hV) i v = 0 := by
  subst hd; subst hI; subst hV; exact ht

private lemma verts01_cast {d d' I I' V V' : ℕ} (hd : d = d') (hI : I = I') (hV : V = V')
    (P : PolytopeRep d I V) (h01 : ∀ v j, P.vert v j = 0 ∨ P.vert v j = 1) :
    ∀ v j, (P.cast hd hI hV).vert v j = 0 ∨ (P.cast hd hI hV).vert v j = 1 := by
  subst hd; subst hI; subst hV; exact h01

theorem unitCubeProd_tight :
    ∀ {d I V : ℕ} (P : PolytopeRep d I V) (k : ℕ), (∀ i, ∃ v, slackMatrix P i v = 0) →
      ∀ i, ∃ v, slackMatrix (unitCubeProd P k) i v = 0 := by
  intro d I V P k htight
  induction k with
  | zero => exact tight_cast (by omega) (by omega) (by omega) P htight
  | succ k ih =>
    refine tight_cast (by omega) (by omega) (by rw [Nat.pow_succ, ← Nat.mul_assoc])
      ((unitCubeProd P k).prod unitIntervalRep) fun i' => ?_
    rcases hi : finSumFinEquiv.symm i' with i₁ | i₂
    · obtain ⟨v₁, hv₁⟩ := ih i₁
      refine ⟨finProdFinEquiv (v₁, 0), ?_⟩
      have hie : i' = finSumFinEquiv (Sum.inl i₁) := by rw [← hi]; simp
      rw [hie]; exact (congr_fun (congr_fun (slackMatrix_prod_submatrix (unitCubeProd P k)
        unitIntervalRep) (Sum.inl i₁)) (v₁, 0)).trans hv₁
    · obtain ⟨v₂, hv₂⟩ := unitIntervalRep_tight i₂
      let v₁ : Fin (V * 2 ^ k) := ⟨0, (unitCubeProd P k).nonempty_V⟩
      refine ⟨finProdFinEquiv (v₁, v₂), ?_⟩
      have hie : i' = finSumFinEquiv (Sum.inr i₂) := by rw [← hi]; simp
      rw [hie]; exact (congr_fun (congr_fun (slackMatrix_prod_submatrix (unitCubeProd P k)
        unitIntervalRep) (Sum.inr i₂)) (v₁, v₂)).trans hv₂

theorem unitCubeProd_verts_01 :
    ∀ {d I V : ℕ} (P : PolytopeRep d I V) (k : ℕ), (∀ v j, P.vert v j = 0 ∨ P.vert v j = 1) →
      ∀ v j, (unitCubeProd P k).vert v j = 0 ∨ (unitCubeProd P k).vert v j = 1 := by
  intro d I V P k hP01
  induction k with
  | zero => exact verts01_cast (by omega) (by omega) (by omega) P hP01
  | succ k ih =>
    refine verts01_cast (by omega) (by omega) (by rw [Nat.pow_succ, ← Nat.mul_assoc])
      ((unitCubeProd P k).prod unitIntervalRep) fun v' j' => ?_
    dsimp only [PolytopeRep.prod]
    cases finSumFinEquiv.symm j' with
    | inl j₁ => exact ih _ j₁
    | inr j₂ => exact unitIntervalRep_01 _ j₂

theorem xc_unitCubeProd :
    ∀ {d I V : ℕ} (P : PolytopeRep d I V) (k : ℕ), (∀ i, ∃ v, slackMatrix P i v = 0) →
      xc (unitCubeProd P k) = xc P + 2 * k := by
  intro d I V P k htight
  induction k with
  | zero => simp [unitCubeProd, xc_cast]
  | succ k ih =>
    simp only [unitCubeProd]
    rw [xc_cast, xc_prod_unitInterval (unitCubeProd P k) (unitCubeProd_tight P k htight), ih]
    omega

lemma nonnegRank_oneProduct_comm {R₁ C₁ R₂ C₂ : Type*}
    (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ) :
    nonnegRank (oneProduct A B) = nonnegRank (oneProduct B A) := by
  have hsub : (oneProduct A B).submatrix (Equiv.sumComm R₂ R₁) (Equiv.prodComm C₂ C₁) = oneProduct B A := by
    ext (r₂ | r₁) ⟨c₂, c₁⟩ <;> rfl
  rw [← hsub, nonnegRank_equiv_congr]

lemma nonnegRank_oneProduct_assoc {R₁ C₁ R₂ C₂ R₃ C₃ : Type*}
    (A : Matrix R₁ C₁ ℝ) (B : Matrix R₂ C₂ ℝ) (C : Matrix R₃ C₃ ℝ) :
    nonnegRank (oneProduct (oneProduct A B) C) = nonnegRank (oneProduct A (oneProduct B C)) := by
  have hsub : (oneProduct A (oneProduct B C)).submatrix (Equiv.sumAssoc R₁ R₂ R₃) (Equiv.prodAssoc C₁ C₂ C₃) =
      oneProduct (oneProduct A B) C := by
    ext ((r₁ | r₂) | r₃) ⟨⟨c₁, c₂⟩, c₃⟩ <;> rfl
  rw [← hsub, nonnegRank_equiv_congr]

private lemma nonnegRank_oneProduct_cast_self {d d' I I' V V' : ℕ}
    (hd : d = d') (hI : I = I') (hV : V = V') (P : PolytopeRep d I V) :
    nonnegRank (oneProduct (slackMatrix (P.cast hd hI hV)) (slackMatrix (P.cast hd hI hV))) =
      nonnegRank (oneProduct (slackMatrix P) (slackMatrix P)) := by
  subst hd; subst hI; subst hV; rfl

theorem xc_unitCubeProd_sq :
    ∀ {d I V : ℕ} (P : PolytopeRep d I V) (k : ℕ), (∀ i, ∃ v, slackMatrix P i v = 0) →
      xc ((unitCubeProd P k).prod (unitCubeProd P k)) = xc (P.prod P) + 4 * k := by
  intro d I V P k htight
  induction k with
  | zero =>
    rw [xc_prod_eq_nonnegRank_oneProduct (unitCubeProd P 0) (unitCubeProd P 0)
        (Or.inr (unitCubeProd_tight P 0 htight)) (Or.inr (unitCubeProd_tight P 0 htight)),
      xc_prod_eq_nonnegRank_oneProduct P P (Or.inr htight) (Or.inr htight)]
    dsimp only [unitCubeProd]
    rw [nonnegRank_oneProduct_cast_self _ _ _ P]
    simp
  | succ k ih =>
    have htk := unitCubeProd_tight P k htight
    have htsk := unitCubeProd_tight P (k + 1) htight
    have : Nonempty (Fin (V * 2 ^ k)) := ⟨⟨0, (unitCubeProd P k).nonempty_V⟩⟩
    have : Nonempty (Fin (V * 2 ^ (k + 1))) := ⟨⟨0, (unitCubeProd P (k + 1)).nonempty_V⟩⟩
    have hprod_k : xc ((unitCubeProd P k).prod (unitCubeProd P k)) =
        nonnegRank (oneProduct (slackMatrix (unitCubeProd P k)) (slackMatrix (unitCubeProd P k))) :=
      xc_prod_eq_nonnegRank_oneProduct _ _ (Or.inr htk) (Or.inr htk)
    have hprod_sk : xc ((unitCubeProd P (k + 1)).prod (unitCubeProd P (k + 1))) =
        nonnegRank (oneProduct (slackMatrix (unitCubeProd P (k + 1))) (slackMatrix (unitCubeProd P (k + 1)))) :=
      xc_prod_eq_nonnegRank_oneProduct _ _ (Or.inr htsk) (Or.inr htsk)
    rw [hprod_sk]
    have hcast_eq : nonnegRank (oneProduct (slackMatrix (unitCubeProd P (k + 1)))
          (slackMatrix (unitCubeProd P (k + 1)))) =
        nonnegRank (oneProduct (slackMatrix ((unitCubeProd P k).prod unitIntervalRep))
          (slackMatrix ((unitCubeProd P k).prod unitIntervalRep))) :=
      nonnegRank_oneProduct_cast_self _ _ _ ((unitCubeProd P k).prod unitIntervalRep)
    rw [hcast_eq]
    have hsub_prod : nonnegRank (oneProduct (slackMatrix ((unitCubeProd P k).prod unitIntervalRep))
          (slackMatrix ((unitCubeProd P k).prod unitIntervalRep))) =
        nonnegRank (oneProduct (oneProduct (slackMatrix (unitCubeProd P k)) (slackMatrix unitIntervalRep))
          (oneProduct (slackMatrix (unitCubeProd P k)) (slackMatrix unitIntervalRep))) := by
      have hsub : (oneProduct (slackMatrix ((unitCubeProd P k).prod unitIntervalRep))
            (slackMatrix ((unitCubeProd P k).prod unitIntervalRep))).submatrix
            (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
            (Equiv.prodCongr finProdFinEquiv finProdFinEquiv) =
          oneProduct (oneProduct (slackMatrix (unitCubeProd P k)) (slackMatrix unitIntervalRep))
            (oneProduct (slackMatrix (unitCubeProd P k)) (slackMatrix unitIntervalRep)) := by
        rw [← slackMatrix_prod_submatrix (unitCubeProd P k) unitIntervalRep, oneProduct_submatrix]
        rfl
      rw [← hsub, nonnegRank_equiv_congr]
    rw [hsub_prod]
    let S_k := slackMatrix (unitCubeProd P k)
    let S_I := slackMatrix unitIntervalRep
    have hS_k : ∀ r c, 0 ≤ S_k r c := slackMatrix_nonneg (unitCubeProd P k)
    have hS_I : ∀ r c, 0 ≤ S_I r c := slackMatrix_nonneg unitIntervalRep
    have htight_prod_k_I : ∀ r, ∃ c, oneProduct S_k S_I r c = 0 := fun r => by
      rcases r with i₁ | i₂
      · obtain ⟨v, hv⟩ := htk i₁; exact ⟨(v, 0), hv⟩
      · obtain ⟨v, hv⟩ := unitIntervalRep_tight i₂; exact ⟨(⟨0, (unitCubeProd P k).nonempty_V⟩, v), hv⟩
    have htight_prod_kk : ∀ r, ∃ c, oneProduct S_k S_k r c = 0 := fun r => by
      rcases r with i₁ | i₂
      · obtain ⟨v, hv⟩ := htk i₁; exact ⟨(v, ⟨0, (unitCubeProd P k).nonempty_V⟩), hv⟩
      · obtain ⟨v, hv⟩ := htk i₂; exact ⟨(⟨0, (unitCubeProd P k).nonempty_V⟩, v), hv⟩
    have h_step1 : nonnegRank (oneProduct (oneProduct S_k S_I) (oneProduct S_k S_I)) =
        nonnegRank (oneProduct (oneProduct S_k S_I) S_k) + 2 := by
      rw [nonnegRank_oneProduct_comm (oneProduct S_k S_I) (oneProduct S_k S_I),
          ← nonnegRank_oneProduct_assoc (oneProduct S_k S_I) S_k S_I]
      exact nonnegRank_oneProduct_unitInterval_right (oneProduct (oneProduct S_k S_I) S_k)
        (oneProduct_nonneg (oneProduct_nonneg hS_k hS_I) hS_k) (fun r => by
          rcases r with r₁ | r₂
          · obtain ⟨c, hc⟩ := htight_prod_k_I r₁; exact ⟨(c, ⟨0, (unitCubeProd P k).nonempty_V⟩), hc⟩
          · obtain ⟨v, hv⟩ := htk r₂; exact ⟨((⟨0, (unitCubeProd P k).nonempty_V⟩, 0), v), hv⟩)
    have h_step2 : nonnegRank (oneProduct (oneProduct S_k S_I) S_k) =
        nonnegRank (oneProduct S_k S_k) + 2 := by
      rw [nonnegRank_oneProduct_comm (oneProduct S_k S_I) S_k,
          ← nonnegRank_oneProduct_assoc S_k S_k S_I]
      exact nonnegRank_oneProduct_unitInterval_right (oneProduct S_k S_k)
        (oneProduct_nonneg hS_k hS_k) htight_prod_kk
    change nonnegRank (oneProduct (oneProduct S_k S_I) (oneProduct S_k S_I)) = xc (P.prod P) + 4 * (k + 1)
    rw [h_step1, h_step2]
    change nonnegRank (oneProduct (slackMatrix (unitCubeProd P k)) (slackMatrix (unitCubeProd P k))) + 2 + 2 =
      xc (P.prod P) + 4 * (k + 1)
    rw [← hprod_k, ih]
    omega

end WedgeAndInterval

end Phase6Mathlib.ZeroOneXC
