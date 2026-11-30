import ZeroOneXCNonadditivity.ProductNonnegRank
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Module 3: Bipartite TU `0/1` Integrality, Pivot Elimination, & Theorem A1

## [PRIMARY_SOURCE_ANCHOR]
- **`arXiv:2611.33631v2` (Minhao Liu, 2026-11-27, §3 / Theorem 3 / §7.3 Question 3):**
  General polytope facet-wedge transfer `xc(\widehat{Q}) = rk_+(M) + 2k` and `0/1` question §7.3 Q3.
- **Theorem A1 (Bipartite TU Binary Lifting & Cube-Wedge Transfer):** Bipartite TU/sign-flip `0/1` polyhedron `polySet01`
  admitting an exact pivot elimination `fullDimRep` (`Q_{01}^{full}`) and a `2D_0`-fold cube-wedged
  lift `cubeWedgedPolytope` (`\widehat{Q}_{01}^{full}`) whose vertices are `0/1`, all facets have
  single-tight irredundant witnesses, and `xc` satisfies exact Property (*) identities (`+ 4D_0`, `+ 8D_0`).

## Module 3 Scope (`Phase6Mathlib.ZeroOneXC`)
1. `BipartiteBinarySpec` and `polySet01` over `[0,1]^{D_0}`.
2. Direct bipartite fractional-set perturbation (`extremePoints_polySet01_binary`) + Krein–Milman
   (`polySet01_eq_convexHull_binary`).
3. Affine pivot elimination (`liftFull`, `projFull`, `fullDimRep`) and `0/1` vertex integrality.
4. General geometric `cubeWedgedPolytope` (product-measure `hset`, `0/1` vertices, `iterWedgeMatrix`
   slack equivalence), `full_dim_of_strict_interior`, `facet_irredundant_of_single_tight_and_interior`,
   and **Theorem A1** (`theorem_A1_cubeWedged_xc`, `theorem_A1_cubeWedged_xc_sq`).
-/

namespace Phase6Mathlib.ZeroOneXC

open Finset Matrix

/-! ## Section 1: Bipartite Binary Spec & Direct Fractional-Set Perturbation -/

section BipartiteBinarySection

/-- Specification of a bipartite `[0,1]`-box equality/inequality polyhedron `Q_{01}`.
  Even/odd parity separates node blocks (`isOdd u`), unary `z`-blocks of width `Kz`, and
  auxiliary `w`-blocks of width `KwRem + 1` (eliminating `w_{p,0}` under pivot elimination). -/
structure BipartiteBinarySpec where
  nU : ℕ
  rC : ℕ
  I : ℕ
  Kz : ℕ
  KwRem : ℕ
  isOdd : Fin nU → Bool
  eqEven : Fin rC → Fin nU
  hEqEven : ∀ p, isOdd (eqEven p) = false
  eqOdd : Fin rC → Option (Fin nU)
  hEqOdd : ∀ p u, eqOdd p = some u → isOdd u = true
  rhsEq : Fin rC → ℤ
  ubEven : Fin I → Fin nU
  hUbEven : ∀ i, isOdd (ubEven i) = false
  ubOdd : Fin I → Option (Fin nU)
  hUbOdd : ∀ i u, ubOdd i = some u → isOdd u = true
  rhsUb : Fin I → ℤ

namespace BipartiteBinarySpec

abbrev Kw (S : BipartiteBinarySpec) : ℕ := S.KwRem + 1

abbrev D0 (S : BipartiteBinarySpec) : ℕ := S.nU * S.Kz + S.rC * (S.KwRem + 1)

abbrev Dfull (S : BipartiteBinarySpec) : ℕ := S.nU * S.Kz + S.rC * S.KwRem

def zIdx (S : BipartiteBinarySpec) (u : Fin S.nU) (s : Fin S.Kz) : Fin S.D0 :=
  finSumFinEquiv (Sum.inl (finProdFinEquiv (u, s)))

def wIdx (S : BipartiteBinarySpec) (p : Fin S.rC) (s : Fin (S.KwRem + 1)) : Fin S.D0 :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (p, s)))

lemma zIdx_inj (S : BipartiteBinarySpec) {u₁ u₂ : Fin S.nU} {s₁ s₂ : Fin S.Kz}
    (h : S.zIdx u₁ s₁ = S.zIdx u₂ s₂) : u₁ = u₂ ∧ s₁ = s₂ := by
  dsimp only [zIdx] at h
  have h1 := finSumFinEquiv.injective h
  have h2 := finProdFinEquiv.injective (Sum.inl.inj h1)
  exact ⟨congr_arg Prod.fst h2, congr_arg Prod.snd h2⟩

lemma wIdx_inj (S : BipartiteBinarySpec) {p₁ p₂ : Fin S.rC} {s₁ s₂ : Fin (S.KwRem + 1)}
    (h : S.wIdx p₁ s₁ = S.wIdx p₂ s₂) : p₁ = p₂ ∧ s₁ = s₂ := by
  dsimp only [wIdx] at h
  have h1 := finSumFinEquiv.injective h
  have h2 := finProdFinEquiv.injective (Sum.inr.inj h1)
  exact ⟨congr_arg Prod.fst h2, congr_arg Prod.snd h2⟩

lemma zIdx_ne_wIdx (S : BipartiteBinarySpec) (u : Fin S.nU) (s₁ : Fin S.Kz)
    (p : Fin S.rC) (s₂ : Fin (S.KwRem + 1)) : S.zIdx u s₁ ≠ S.wIdx p s₂ := by
  intro h
  have h1 := finSumFinEquiv.injective h
  exact Sum.inl_ne_inr h1

lemma fin_D0_cases (S : BipartiteBinarySpec) {P : Fin S.D0 → Prop}
    (hz : ∀ u s, P (S.zIdx u s)) (hw : ∀ p s, P (S.wIdx p s)) : ∀ r, P r := by
  intro r
  have hr : r = finSumFinEquiv (finSumFinEquiv.symm r) := (finSumFinEquiv.apply_symm_apply r).symm
  rw [hr]
  rcases finSumFinEquiv.symm r with x | y
  · have hx : x = finProdFinEquiv (finProdFinEquiv.symm x) := (finProdFinEquiv.apply_symm_apply x).symm
    rw [hx]
    exact hz (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
  · have hy : y = finProdFinEquiv (finProdFinEquiv.symm y) := (finProdFinEquiv.apply_symm_apply y).symm
    rw [hy]
    exact hw (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2

def zSum (S : BipartiteBinarySpec) (x : Fin S.D0 → ℝ) (u : Fin S.nU) : ℝ :=
  ∑ s : Fin S.Kz, x (S.zIdx u s)

def wSum (S : BipartiteBinarySpec) (x : Fin S.D0 → ℝ) (p : Fin S.rC) : ℝ :=
  ∑ s : Fin (S.KwRem + 1), x (S.wIdx p s)

def optZSum (S : BipartiteBinarySpec) (x : Fin S.D0 → ℝ) : Option (Fin S.nU) → ℝ
  | none => 0
  | some u => S.zSum x u

lemma zSum_add (S : BipartiteBinarySpec) (x y : Fin S.D0 → ℝ) (u : Fin S.nU) :
    S.zSum (x + y) u = S.zSum x u + S.zSum y u := by
  simp only [zSum, Pi.add_apply, Finset.sum_add_distrib]

lemma zSum_sub (S : BipartiteBinarySpec) (x y : Fin S.D0 → ℝ) (u : Fin S.nU) :
    S.zSum (x - y) u = S.zSum x u - S.zSum y u := by
  simp only [zSum, Pi.sub_apply, Finset.sum_sub_distrib]

lemma zSum_smul (S : BipartiteBinarySpec) (c : ℝ) (x : Fin S.D0 → ℝ) (u : Fin S.nU) :
    S.zSum (c • x) u = c * S.zSum x u := by
  simp only [zSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma wSum_add (S : BipartiteBinarySpec) (x y : Fin S.D0 → ℝ) (p : Fin S.rC) :
    S.wSum (x + y) p = S.wSum x p + S.wSum y p := by
  simp only [wSum, Pi.add_apply, Finset.sum_add_distrib]

lemma wSum_sub (S : BipartiteBinarySpec) (x y : Fin S.D0 → ℝ) (p : Fin S.rC) :
    S.wSum (x - y) p = S.wSum x p - S.wSum y p := by
  simp only [wSum, Pi.sub_apply, Finset.sum_sub_distrib]

lemma wSum_smul (S : BipartiteBinarySpec) (c : ℝ) (x : Fin S.D0 → ℝ) (p : Fin S.rC) :
    S.wSum (c • x) p = c * S.wSum x p := by
  simp only [wSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma optZSum_add (S : BipartiteBinarySpec) (x y : Fin S.D0 → ℝ) (o : Option (Fin S.nU)) :
    S.optZSum (x + y) o = S.optZSum x o + S.optZSum y o := by
  cases o <;> simp [optZSum, zSum_add]

lemma optZSum_sub (S : BipartiteBinarySpec) (x y : Fin S.D0 → ℝ) (o : Option (Fin S.nU)) :
    S.optZSum (x - y) o = S.optZSum x o - S.optZSum y o := by
  cases o <;> simp [optZSum, zSum_sub]

lemma optZSum_smul (S : BipartiteBinarySpec) (c : ℝ) (x : Fin S.D0 → ℝ) (o : Option (Fin S.nU)) :
    S.optZSum (c • x) o = c * S.optZSum x o := by
  cases o <;> simp [optZSum, zSum_smul]

/-- Ambient `0/1` box polyhedron `Q_{01} ⊆ [0,1]^{D_0}` defined by `S`. -/
def polySet01 (S : BipartiteBinarySpec) : Set (Fin S.D0 → ℝ) :=
  { x | (∀ r, 0 ≤ x r ∧ x r ≤ 1) ∧
        (∀ p, S.zSum x (S.eqEven p) + S.optZSum x (S.eqOdd p) - S.wSum x p = (S.rhsEq p : ℝ)) ∧
        (∀ i, (S.rhsUb i : ℝ) ≤ S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i)) }

lemma mem_polySet01_iff (S : BipartiteBinarySpec) (x : Fin S.D0 → ℝ) :
    x ∈ S.polySet01 ↔
      (∀ r, 0 ≤ x r ∧ x r ≤ 1) ∧
      (∀ p, S.zSum x (S.eqEven p) + S.optZSum x (S.eqOdd p) - S.wSum x p = (S.rhsEq p : ℝ)) ∧
      (∀ i, (S.rhsUb i : ℝ) ≤ S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i)) :=
  Iff.rfl

/-- Set of `0/1` binary feasible points of `polySet01`. -/
def binVerts (S : BipartiteBinarySpec) : Set (Fin S.D0 → ℝ) :=
  { x ∈ S.polySet01 | ∀ r, x r = 0 ∨ x r = 1 }

lemma binVerts_finite (S : BipartiteBinarySpec) : S.binVerts.Finite := by
  refine (Set.finite_range (fun b : Fin S.D0 → Bool => fun r => if b r then (1 : ℝ) else 0)).subset ?_
  rintro x ⟨_, hx01⟩
  refine ⟨fun r => decide (x r = 1), funext fun r => ?_⟩
  rcases hx01 r with h0 | h1
  · simp [h0]
  · simp [h1]

lemma convex_polySet01 (S : BipartiteBinarySpec) : Convex ℝ S.polySet01 := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun r => ?_, fun p => ?_, fun i => ?_⟩
  · have hx01 := hx.1 r
    have hy01 := hy.1 r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · nlinarith
    · nlinarith
  · rw [zSum_add, zSum_smul, zSum_smul, optZSum_add, optZSum_smul, optZSum_smul,
        wSum_add, wSum_smul, wSum_smul]
    have hxp := hx.2.1 p
    have hyp := hy.2.1 p
    have hcomb : a * (S.zSum x (S.eqEven p) + S.optZSum x (S.eqOdd p) - S.wSum x p) +
        b * (S.zSum y (S.eqEven p) + S.optZSum y (S.eqOdd p) - S.wSum y p) =
        (a + b) * (S.rhsEq p : ℝ) := by rw [hxp, hyp]; ring
    rw [hab, one_mul] at hcomb
    linarith
  · rw [zSum_add, zSum_smul, zSum_smul, optZSum_add, optZSum_smul, optZSum_smul]
    have hxi := hx.2.2 i
    have hyi := hy.2.2 i
    have hcomb : (a + b) * (S.rhsUb i : ℝ) ≤
        a * (S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i)) +
        b * (S.zSum y (S.ubEven i) + S.optZSum y (S.ubOdd i)) := by
      have ha1 := mul_le_mul_of_nonneg_left hxi ha
      have hb1 := mul_le_mul_of_nonneg_left hyi hb
      linarith
    rw [hab, one_mul] at hcomb
    linarith

private lemma continuous_finset_sum' {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hc : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hc]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isCompact_polySet01 (S : BipartiteBinarySpec) : IsCompact S.polySet01 := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin S.D0 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : S.polySet01 ⊆ Set.pi Set.univ fun _ : Fin S.D0 => Set.Icc (0 : ℝ) 1 :=
    fun x hx r _ => hx.1 r
  have hclosed : IsClosed S.polySet01 := by
    have heq_set : S.polySet01 =
        (⋂ r : Fin S.D0, { x : Fin S.D0 → ℝ | x r ∈ Set.Icc (0 : ℝ) 1 }) ∩
        (⋂ p : Fin S.rC, { x | S.zSum x (S.eqEven p) + S.optZSum x (S.eqOdd p) -
            S.wSum x p = (S.rhsEq p : ℝ) }) ∩
        (⋂ i : Fin S.I, { x | (S.rhsUb i : ℝ) ≤
            S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i) }) := by
      ext x
      simp only [polySet01, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Icc,
        and_assoc]
    rw [heq_set]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun r => isClosed_Icc.preimage (continuous_apply r)
    · refine isClosed_iInter fun p => ?_
      have hcont : Continuous fun x : Fin S.D0 → ℝ =>
          S.zSum x (S.eqEven p) + S.optZSum x (S.eqOdd p) - S.wSum x p := by
        have hz : ∀ u, Continuous fun x : Fin S.D0 → ℝ => S.zSum x u := fun u =>
          continuous_finset_sum' _ _ fun s _ => continuous_apply (S.zIdx u s)
        have ho : Continuous fun x : Fin S.D0 → ℝ => S.optZSum x (S.eqOdd p) := by
          cases S.eqOdd p with
          | none => exact continuous_const
          | some u => exact hz u
        have hw : Continuous fun x : Fin S.D0 → ℝ => S.wSum x p :=
          continuous_finset_sum' _ _ fun s _ => continuous_apply (S.wIdx p s)
        exact ((hz _).add ho).sub hw
      exact isClosed_eq hcont continuous_const
    · refine isClosed_iInter fun i => ?_
      have hcont : Continuous fun x : Fin S.D0 → ℝ =>
          S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i) := by
        have hz : ∀ u, Continuous fun x : Fin S.D0 → ℝ => S.zSum x u := fun u =>
          continuous_finset_sum' _ _ fun s _ => continuous_apply (S.zIdx u s)
        have ho : Continuous fun x : Fin S.D0 → ℝ => S.optZSum x (S.ubOdd i) := by
          cases S.ubOdd i with
          | none => exact continuous_const
          | some u => exact hz u
        exact (hz _).add ho
      exact isClosed_le continuous_const hcont
  exact hbox.of_isClosed_subset hclosed hsub

private lemma perturbation_not_extreme {n : ℕ} {A : Set (Fin n → ℝ)} {x d : Fin n → ℝ}
    (hd : d ≠ 0) {ε : ℝ} (hε : 0 < ε) (hp : x + ε • d ∈ A) (hm : x - ε • d ∈ A) :
    x ∉ A.extremePoints ℝ := by
  intro hx
  have hseg : x ∈ segment ℝ (x + ε • d) (x - ε • d) := by
    refine ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j
    simp
    ring
  rcases (mem_extremePoints_iff_forall_segment.mp hx).2 _ hp _ hm hseg with h1 | h2
  · have h0 : ε • d = 0 := by
      have : x + ε • d - x = 0 := by rw [h1, sub_self]
      simpa using this
    exact hd ((smul_eq_zero.mp h0).resolve_left hε.ne')
  · have h0 : ε • d = 0 := by
      have : x - (x - ε • d) = 0 := by rw [h2, sub_self]
      simpa using this
    exact hd ((smul_eq_zero.mp h0).resolve_left hε.ne')

private lemma sum_int_of_binary {α : Type*} [Fintype α] (f : α → ℝ)
    (h01 : ∀ a, f a = 0 ∨ f a = 1) : ∃ z : ℤ, ∑ a : α, f a = (z : ℝ) := by
  classical
  refine ⟨((Finset.univ.filter fun a => f a = 1).card : ℤ), ?_⟩
  have heq : ∑ a : α, f a = ∑ a : α, if f a = 1 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases h01 a with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [heq, Finset.sum_boole]
  norm_cast

private lemma sum_not_int_of_unique_frac {α : Type*} [Fintype α] (f : α → ℝ) (a₀ : α)
    (h01 : ∀ a ≠ a₀, f a = 0 ∨ f a = 1) (hf0 : 0 < f a₀) (hf1 : f a₀ < 1) :
    ∀ z : ℤ, ∑ a : α, f a ≠ (z : ℝ) := by
  classical
  let g : α → ℝ := fun a => if a = a₀ then 0 else f a
  have hg01 : ∀ a, g a = 0 ∨ g a = 1 := fun a => by
    dsimp only [g]
    by_cases h : a = a₀
    · left; simp [h]
    · simp [h]; exact h01 a h
  obtain ⟨m, hm⟩ := sum_int_of_binary g hg01
  have hsum : ∑ a : α, f a = f a₀ + (m : ℝ) := by
    have hsplit : ∑ a : α, f a = f a₀ + ∑ a : α, g a := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a₀)]
      have hg0 : g a₀ = 0 := by simp [g]
      rw [hg0, zero_add]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
      simp [g, hne]
    rw [hsplit, hm]
  intro z hz
  have hdiff : f a₀ = ((z - m : ℤ) : ℝ) := by push_cast; linarith
  have hlt1 : (0 : ℤ) < z - m := by exact_mod_cast (hdiff ▸ hf0)
  have hlt2 : z - m < (1 : ℤ) := by exact_mod_cast (hdiff ▸ hf1)
  omega

private lemma apply_spec_perturbation (S : BipartiteBinarySpec) (x : Fin S.D0 → ℝ)
    (hx : x ∈ S.polySet01) (hxExt : x ∈ S.polySet01.extremePoints ℝ)
    (d : Fin S.D0 → ℝ) (hd : d ≠ 0)
    (hd_frac : ∀ r, d r ≠ 0 → 0 < x r ∧ x r < 1)
    (hd_bd : ∀ r, d r = 0 ∨ d r = 1 ∨ d r = -1)
    (hd_eq : ∀ p, S.zSum d (S.eqEven p) + S.optZSum d (S.eqOdd p) - S.wSum d p = 0)
    (hd_ub : ∀ i, (S.zSum d (S.ubEven i) + S.optZSum d (S.ubOdd i) = 0) ∨
      ((S.rhsUb i : ℝ) < S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i) ∧
       -2 ≤ S.zSum d (S.ubEven i) + S.optZSum d (S.ubOdd i) ∧
       S.zSum d (S.ubEven i) + S.optZSum d (S.ubOdd i) ≤ 2)) : False := by
  classical
  let mBox : Fin S.D0 → ℝ := fun r => if d r = 0 then 1 else min (x r) (1 - x r)
  let mUb : Fin S.I → ℝ := fun i =>
    if S.zSum d (S.ubEven i) + S.optZSum d (S.ubOdd i) = 0 then 1
    else (S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i) - (S.rhsUb i : ℝ)) / 2
  let S_eps : Finset ℝ := insert 1 ((Finset.univ.image mBox) ∪ (Finset.univ.image mUb))
  have hmBox_pos : ∀ r, 0 < mBox r := fun r => by
    dsimp only [mBox]
    split_ifs with h0
    · norm_num
    · obtain ⟨h0, h1⟩ := hd_frac r h0
      exact lt_min h0 (sub_pos.mpr h1)
  have hmUb_pos : ∀ i, 0 < mUb i := fun i => by
    dsimp only [mUb]
    split_ifs with h0
    · norm_num
    · rcases hd_ub i with heq | ⟨hlt, _⟩
      · exact False.elim (h0 heq)
      · linarith
  have hSep_pos : ∀ t ∈ S_eps, 0 < t := by
    intro t ht
    simp only [S_eps, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at ht
    rcases ht with rfl | ⟨r, _, rfl⟩ | ⟨i, _, rfl⟩
    · norm_num
    · exact hmBox_pos r
    · exact hmUb_pos i
  let ε : ℝ := S_eps.min' (Finset.insert_nonempty _ _)
  have hε_pos : 0 < ε := hSep_pos _ (Finset.min'_mem _ _)
  have hε_box : ∀ r, ε ≤ mBox r := fun r => Finset.min'_le _ _ (by
    simp [S_eps])
  have hε_ub : ∀ i, ε ≤ mUb i := fun i => Finset.min'_le _ _ (by
    simp [S_eps])
  have hpm : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → x + (sgn * ε) • d ∈ S.polySet01 := by
    intro sgn hsgn
    refine ⟨fun r => ?_, fun p => ?_, fun i => ?_⟩
    · have hx01 := hx.1 r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases hd_bd r with h0 | h1 | hm1
      · simp [h0, hx01.1, hx01.2]
      · have hm : ε ≤ min (x r) (1 - x r) := by
          have := hε_box r; dsimp only [mBox] at this
          rw [show (if d r = 0 then 1 else min (x r) (1 - x r)) = min (x r) (1 - x r) by
            simp [h1]] at this
          exact this
        have hlo : ε ≤ x r := hm.trans (min_le_left _ _)
        have hhi : ε ≤ 1 - x r := hm.trans (min_le_right _ _)
        rcases hsgn with rfl | rfl <;> [rw [one_mul, h1, mul_one]; rw [neg_one_mul, h1, mul_one]] <;>
          constructor <;> linarith
      · have hm : ε ≤ min (x r) (1 - x r) := by
          have := hε_box r; dsimp only [mBox] at this
          rw [show (if d r = 0 then 1 else min (x r) (1 - x r)) = min (x r) (1 - x r) by
            simp [hm1]] at this
          exact this
        have hlo : ε ≤ x r := hm.trans (min_le_left _ _)
        have hhi : ε ≤ 1 - x r := hm.trans (min_le_right _ _)
        rcases hsgn with rfl | rfl <;> [rw [one_mul, hm1]; rw [neg_one_mul, hm1]] <;>
          constructor <;> linarith
    · rw [zSum_add, zSum_smul, optZSum_add, optZSum_smul, wSum_add, wSum_smul]
      have hxp := hx.2.1 p
      have hdp := hd_eq p
      calc
        S.zSum x (S.eqEven p) + sgn * ε * S.zSum d (S.eqEven p) +
            (S.optZSum x (S.eqOdd p) + sgn * ε * S.optZSum d (S.eqOdd p)) -
            (S.wSum x p + sgn * ε * S.wSum d p)
          = (S.zSum x (S.eqEven p) + S.optZSum x (S.eqOdd p) - S.wSum x p) +
            (sgn * ε) * (S.zSum d (S.eqEven p) + S.optZSum d (S.eqOdd p) - S.wSum d p) := by ring
        _ = (S.rhsEq p : ℝ) := by rw [hxp, hdp, mul_zero, add_zero]
    · rw [zSum_add, zSum_smul, optZSum_add, optZSum_smul]
      have hxi := hx.2.2 i
      rcases hd_ub i with h0 | ⟨hlt, hge2, hle2⟩
      · have hsum_eq : S.zSum x (S.ubEven i) + (sgn * ε) * S.zSum d (S.ubEven i) +
            (S.optZSum x (S.ubOdd i) + (sgn * ε) * S.optZSum d (S.ubOdd i)) =
            S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i) := by
          calc
            _ = (S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i)) +
                (sgn * ε) * (S.zSum d (S.ubEven i) + S.optZSum d (S.ubOdd i)) := by ring
            _ = S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i) := by rw [h0, mul_zero, add_zero]
        linarith
      · by_cases hdz : S.zSum d (S.ubEven i) + S.optZSum d (S.ubOdd i) = 0
        · have hsum_eq : S.zSum x (S.ubEven i) + (sgn * ε) * S.zSum d (S.ubEven i) +
              (S.optZSum x (S.ubOdd i) + (sgn * ε) * S.optZSum d (S.ubOdd i)) =
              S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i) := by
            calc
              _ = (S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i)) +
                  (sgn * ε) * (S.zSum d (S.ubEven i) + S.optZSum d (S.ubOdd i)) := by ring
              _ = S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i) := by rw [hdz, mul_zero, add_zero]
          linarith
        · have hm : ε ≤ (S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i) - (S.rhsUb i : ℝ)) / 2 := by
            have := hε_ub i; dsimp only [mUb] at this
            simpa [hdz] using this
          have hsum_eq : S.zSum x (S.ubEven i) + (sgn * ε) * S.zSum d (S.ubEven i) +
              (S.optZSum x (S.ubOdd i) + (sgn * ε) * S.optZSum d (S.ubOdd i)) =
              (S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i)) +
              (sgn * ε) * (S.zSum d (S.ubEven i) + S.optZSum d (S.ubOdd i)) := by ring
          rw [hsum_eq]
          rcases hsgn with rfl | rfl <;> nlinarith
  have hp1 : x + ε • d ∈ S.polySet01 := by simpa using hpm 1 (Or.inl rfl)
  have hm1 : x - ε • d ∈ S.polySet01 := by
    simpa [sub_eq_add_neg, neg_smul] using hpm (-1) (Or.inr rfl)
  exact perturbation_not_extreme hd hε_pos hp1 hm1 hxExt

private lemma exists_unique_frac_of_not_two {α : Type*} [Fintype α] (f : α → ℝ)
    (h01 : ∀ a, 0 ≤ f a ∧ f a ≤ 1)
    (hno2 : ¬ ∃ a₁ a₂ : α, a₁ ≠ a₂ ∧ (0 < f a₁ ∧ f a₁ < 1) ∧ (0 < f a₂ ∧ f a₂ < 1))
    (a₀ : α) (ha₀ : 0 < f a₀ ∧ f a₀ < 1) :
    ∀ a ≠ a₀, f a = 0 ∨ f a = 1 := by
  intro a hne
  by_contra hc
  have hfa : 0 < f a ∧ f a < 1 := by
    have := h01 a
    exact ⟨lt_of_le_of_ne this.1 (fun h => hc (Or.inl h.symm)),
           lt_of_le_of_ne this.2 (fun h => hc (Or.inr h))⟩
  exact hno2 ⟨a₀, a, hne.symm, ha₀, hfa⟩

/-- Direct bipartite fractional-set perturbation: every extreme point of `polySet01` lies in `{0,1}^{D_0}`. -/
theorem extremePoints_polySet01_binary (S : BipartiteBinarySpec) :
    S.polySet01.extremePoints ℝ ⊆ S.binVerts := by
  classical
  intro x hxExt
  have hx : x ∈ S.polySet01 := extremePoints_subset hxExt
  refine ⟨hx, fun r₀ => ?_⟩
  by_contra hr01
  let isFrac : Fin S.D0 → Prop := fun r => 0 < x r ∧ x r < 1
  have hr₀_frac : isFrac r₀ := by
    have := hx.1 r₀
    exact ⟨lt_of_le_of_ne this.1 (fun h => hr01 (Or.inl h.symm)),
           lt_of_le_of_ne this.2 (fun h => hr01 (Or.inr h))⟩
  by_cases hz2 : ∃ u : Fin S.nU, ∃ s₁ s₂ : Fin S.Kz, s₁ ≠ s₂ ∧
      isFrac (S.zIdx u s₁) ∧ isFrac (S.zIdx u s₂)
  · rcases hz2 with ⟨u, s₁, s₂, hne, hs₁, hs₂⟩
    let d : Fin S.D0 → ℝ := fun r =>
      if r = S.zIdx u s₁ then 1 else if r = S.zIdx u s₂ then -1 else 0
    have hidx_ne : S.zIdx u s₁ ≠ S.zIdx u s₂ := fun h => hne (S.zIdx_inj h).2
    have hd_nz : d ≠ 0 := fun h => by
      have := congr_fun h (S.zIdx u s₁); simp [d] at this
    have hzSum_d : ∀ u', S.zSum d u' = 0 := fun u' => by
      dsimp only [zSum, d]
      by_cases hu : u' = u
      · subst hu
        calc
          (∑ s : Fin S.Kz, if S.zIdx u' s = S.zIdx u' s₁ then (1 : ℝ) else
              if S.zIdx u' s = S.zIdx u' s₂ then -1 else 0)
            = ∑ s : Fin S.Kz, ((if s = s₁ then (1 : ℝ) else 0) + if s = s₂ then -1 else 0) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                by_cases h1 : s = s₁
                · subst h1; simp [hne]
                · by_cases h2 : s = s₂
                  · subst h2
                    have hn12 : S.zIdx u' s ≠ S.zIdx u' s₁ := fun h => hne (S.zIdx_inj h).2.symm
                    simp [h1, hn12]
                  · have hn1 : S.zIdx u' s ≠ S.zIdx u' s₁ := fun h => h1 (S.zIdx_inj h).2
                    have hn2 : S.zIdx u' s ≠ S.zIdx u' s₂ := fun h => h2 (S.zIdx_inj h).2
                    simp [h1, h2, hn1, hn2]
          _ = 0 := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
                simp
      · refine Finset.sum_eq_zero fun s _ => ?_
        have hn1 : S.zIdx u' s ≠ S.zIdx u s₁ := fun h => hu (S.zIdx_inj h).1
        have hn2 : S.zIdx u' s ≠ S.zIdx u s₂ := fun h => hu (S.zIdx_inj h).1
        simp [hn1, hn2]
    have hwSum_d : ∀ p, S.wSum d p = 0 := fun p =>
      Finset.sum_eq_zero fun s _ => by
        simp [d, (S.zIdx_ne_wIdx u s₁ p s).symm, (S.zIdx_ne_wIdx u s₂ p s).symm]
    exact apply_spec_perturbation S x hx hxExt d hd_nz
      (fun r hdr => by
        dsimp only [d] at hdr
        split_ifs at hdr with h1 h2
        · exact h1 ▸ hs₁
        · exact h2 ▸ hs₂
        · exact False.elim (hdr rfl))
      (fun r => by dsimp only [d]; split_ifs <;> simp)
      (fun p => by
        have ho : S.optZSum d (S.eqOdd p) = 0 := by cases S.eqOdd p <;> simp [optZSum, hzSum_d]
        rw [hzSum_d, ho, hwSum_d]; ring)
      (fun i => Or.inl (by
        have ho : S.optZSum d (S.ubOdd i) = 0 := by cases S.ubOdd i <;> simp [optZSum, hzSum_d]
        rw [hzSum_d, ho, add_zero]))
  · by_cases hw2 : ∃ p : Fin S.rC, ∃ s₁ s₂ : Fin (S.KwRem + 1), s₁ ≠ s₂ ∧
        isFrac (S.wIdx p s₁) ∧ isFrac (S.wIdx p s₂)
    · rcases hw2 with ⟨p, s₁, s₂, hne, hs₁, hs₂⟩
      let d : Fin S.D0 → ℝ := fun r =>
        if r = S.wIdx p s₁ then 1 else if r = S.wIdx p s₂ then -1 else 0
      have hd_nz : d ≠ 0 := fun h => by
        have := congr_fun h (S.wIdx p s₁); simp [d] at this
      have hzSum_d : ∀ u, S.zSum d u = 0 := fun u =>
        Finset.sum_eq_zero fun s _ => by
          simp [d, S.zIdx_ne_wIdx u s p s₁, S.zIdx_ne_wIdx u s p s₂]
      have hwSum_d : ∀ p', S.wSum d p' = 0 := fun p' => by
        dsimp only [wSum, d]
        by_cases hp : p' = p
        · subst hp
          calc
            (∑ s : Fin (S.KwRem + 1), if S.wIdx p' s = S.wIdx p' s₁ then (1 : ℝ) else
                if S.wIdx p' s = S.wIdx p' s₂ then -1 else 0)
              = ∑ s : Fin (S.KwRem + 1),
                  ((if s = s₁ then (1 : ℝ) else 0) + if s = s₂ then -1 else 0) := by
                  refine Finset.sum_congr rfl fun s _ => ?_
                  by_cases h1 : s = s₁
                  · subst h1; simp [hne]
                  · by_cases h2 : s = s₂
                    · subst h2
                      have hn12 : S.wIdx p' s ≠ S.wIdx p' s₁ := fun h => hne (S.wIdx_inj h).2.symm
                      simp [h1, hn12]
                    · have hn1 : S.wIdx p' s ≠ S.wIdx p' s₁ := fun h => h1 (S.wIdx_inj h).2
                      have hn2 : S.wIdx p' s ≠ S.wIdx p' s₂ := fun h => h2 (S.wIdx_inj h).2
                      simp [h1, h2, hn1, hn2]
            _ = 0 := by
                  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
                  simp
        · refine Finset.sum_eq_zero fun s _ => ?_
          have hn1 : S.wIdx p' s ≠ S.wIdx p s₁ := fun h => hp (S.wIdx_inj h).1
          have hn2 : S.wIdx p' s ≠ S.wIdx p s₂ := fun h => hp (S.wIdx_inj h).1
          simp [hn1, hn2]
      exact apply_spec_perturbation S x hx hxExt d hd_nz
        (fun r hdr => by
          dsimp only [d] at hdr
          split_ifs at hdr with h1 h2
          · exact h1 ▸ hs₁
          · exact h2 ▸ hs₂
          · exact False.elim (hdr rfl))
        (fun r => by dsimp only [d]; split_ifs <;> simp)
        (fun p' => by
          have ho : S.optZSum d (S.eqOdd p') = 0 := by cases S.eqOdd p' <;> simp [optZSum, hzSum_d]
          rw [hzSum_d, ho, hwSum_d]; ring)
        (fun i => Or.inl (by
          have ho : S.optZSum d (S.ubOdd i) = 0 := by cases S.ubOdd i <;> simp [optZSum, hzSum_d]
          rw [hzSum_d, ho, add_zero]))
    · -- Case 2: each z-block and w-block has at most 1 fractional coordinate
      let Fz : Finset (Fin S.nU) := Finset.univ.filter fun u => ∃ s : Fin S.Kz, isFrac (S.zIdx u s)
      have hz_no2_u : ∀ u : Fin S.nU, ¬ ∃ s₁ s₂ : Fin S.Kz, s₁ ≠ s₂ ∧
          isFrac (S.zIdx u s₁) ∧ isFrac (S.zIdx u s₂) := fun u h => hz2 ⟨u, h⟩
      have hw_no2_p : ∀ p : Fin S.rC, ¬ ∃ s₁ s₂ : Fin (S.KwRem + 1), s₁ ≠ s₂ ∧
          isFrac (S.wIdx p s₁) ∧ isFrac (S.wIdx p s₂) := fun p h => hw2 ⟨p, h⟩
      have hz_int : ∀ u, u ∉ Fz → ∃ m : ℤ, S.zSum x u = (m : ℝ) := fun u hu => by
        refine sum_int_of_binary (fun s => x (S.zIdx u s)) fun s => ?_
        have hx01 := hx.1 (S.zIdx u s)
        by_contra hc
        exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, s,
          lt_of_le_of_ne hx01.1 (fun h => hc (Or.inl h.symm)),
          lt_of_le_of_ne hx01.2 (fun h => hc (Or.inr h))⟩)
      let sz : ∀ u ∈ Fz, Fin S.Kz := fun u hu =>
        Classical.choose (Finset.mem_filter.mp hu).2
      have hsz_frac : ∀ (u : Fin S.nU) (hu : u ∈ Fz), isFrac (S.zIdx u (sz u hu)) := fun u hu =>
        Classical.choose_spec (Finset.mem_filter.mp hu).2
      have hz_not_int : ∀ u ∈ Fz, ∀ m : ℤ, S.zSum x u ≠ (m : ℝ) := fun u hu =>
        sum_not_int_of_unique_frac (fun s => x (S.zIdx u s)) (sz u hu)
          (exists_unique_frac_of_not_two (fun s => x (S.zIdx u s))
            (fun s => hx.1 (S.zIdx u s)) (hz_no2_u u) (sz u hu) (hsz_frac u hu))
          (hsz_frac u hu).1 (hsz_frac u hu).2
      have hopt_int : ∀ o : Option (Fin S.nU), ¬ (∃ u, o = some u ∧ u ∈ Fz) →
          ∃ m : ℤ, S.optZSum x o = (m : ℝ) := fun o ho => by
        cases o with
        | none => exact ⟨0, by simp [optZSum]⟩
        | some u => exact hz_int u fun hu => ho ⟨u, rfl, hu⟩
      have hopt_not_int : ∀ o : Option (Fin S.nU), (∃ u, o = some u ∧ u ∈ Fz) →
          ∀ m : ℤ, S.optZSum x o ≠ (m : ℝ) := fun o ⟨u, ho, hu⟩ => by
        subst ho; exact hz_not_int u hu
      have hw_nofrac_int : ∀ p, (¬ ∃ s, isFrac (S.wIdx p s)) →
          ∃ m : ℤ, S.wSum x p = (m : ℝ) := fun p hp => by
        refine sum_int_of_binary (fun s => x (S.wIdx p s)) fun s => ?_
        have hx01 := hx.1 (S.wIdx p s)
        by_contra hc
        exact hp ⟨s, lt_of_le_of_ne hx01.1 (fun h => hc (Or.inl h.symm)),
                    lt_of_le_of_ne hx01.2 (fun h => hc (Or.inr h))⟩
      have hFz_ne : Fz.Nonempty := by
        by_contra hFzE
        rw [Finset.not_nonempty_iff_eq_empty] at hFzE
        have hnotZ : ∀ u, u ∉ Fz := fun u hu => by simp [hFzE] at hu
        have hw_all_int : ∀ p, ∃ m : ℤ, S.wSum x p = (m : ℝ) := fun p => by
          obtain ⟨m1, hm1⟩ := hz_int (S.eqEven p) (hnotZ _)
          obtain ⟨m2, hm2⟩ := hopt_int (S.eqOdd p) (fun ⟨u, _, hu⟩ => hnotZ u hu)
          refine ⟨m1 + m2 - S.rhsEq p, ?_⟩
          have hxp := hx.2.1 p
          push_cast; linarith
        have hw_no_frac : ∀ p s, ¬ isFrac (S.wIdx p s) := fun p s hs => by
          obtain ⟨m, hm⟩ := hw_all_int p
          exact sum_not_int_of_unique_frac (fun t => x (S.wIdx p t)) s
            (exists_unique_frac_of_not_two (fun t => x (S.wIdx p t))
              (fun t => hx.1 (S.wIdx p t)) (hw_no2_p p) s hs) hs.1 hs.2 m hm
        have hno_r : ¬ isFrac r₀ := S.fin_D0_cases (P := fun r => ¬ isFrac r)
          (fun u s hfr => hnotZ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hfr⟩))
          hw_no_frac r₀
        exact hno_r hr₀_frac
      have hw_frac_of_xor : ∀ p,
          ((S.eqEven p ∈ Fz ∧ ¬ (∃ u, S.eqOdd p = some u ∧ u ∈ Fz)) ∨
           (S.eqEven p ∉ Fz ∧ (∃ u, S.eqOdd p = some u ∧ u ∈ Fz))) →
          ∃ s, isFrac (S.wIdx p s) := fun p hxor => by
        by_contra hno
        obtain ⟨mw, hmw⟩ := hw_nofrac_int p hno
        have hxp := hx.2.1 p
        rcases hxor with ⟨he, ho⟩ | ⟨he, ho⟩
        · obtain ⟨m2, hm2⟩ := hopt_int (S.eqOdd p) ho
          exact hz_not_int (S.eqEven p) he (mw + S.rhsEq p - m2) (by push_cast; linarith)
        · obtain ⟨m1, hm1⟩ := hz_int (S.eqEven p) he
          exact hopt_not_int (S.eqOdd p) ho (mw + S.rhsEq p - m1) (by push_cast; linarith)
      let oddFz (o : Option (Fin S.nU)) : Prop := ∃ u, o = some u ∧ u ∈ Fz
      let dz : Fin S.nU → Fin S.Kz → ℝ := fun u s =>
        if hu : u ∈ Fz then (if s = sz u hu then (if S.isOdd u then -1 else 1) else 0) else 0
      let dw : Fin S.rC → Fin (S.KwRem + 1) → ℝ := fun p s =>
        if h : (S.eqEven p ∈ Fz ∧ ¬ oddFz (S.eqOdd p)) ∨
               (S.eqEven p ∉ Fz ∧ oddFz (S.eqOdd p)) then
          let sw := Classical.choose (hw_frac_of_xor p h)
          if s = sw then (if S.eqEven p ∈ Fz then 1 else -1) else 0
        else 0
      let d : Fin S.D0 → ℝ := fun r => (finSumFinEquiv.symm r).elim
        (fun x => dz (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2)
        (fun y => dw (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2)
      have hd_z : ∀ u s, d (S.zIdx u s) = dz u s := fun u s => by
        dsimp only [d, zIdx]; rw [Equiv.symm_apply_apply, Sum.elim_inl, Equiv.symm_apply_apply]
      have hd_w : ∀ p s, d (S.wIdx p s) = dw p s := fun p s => by
        dsimp only [d, wIdx]; rw [Equiv.symm_apply_apply, Sum.elim_inr, Equiv.symm_apply_apply]
      have hzSum_d : ∀ u, S.zSum d u = if u ∈ Fz then (if S.isOdd u then -1 else 1) else 0 := fun u => by
        dsimp only [zSum]
        simp_rw [hd_z]
        by_cases hu : u ∈ Fz
        · simp [dz, hu, Finset.sum_ite_eq']
        · simp [dz, hu]
      have hoptZSum_d_eq : ∀ o : Option (Fin S.nU),
          (∀ u, o = some u → S.isOdd u = true) →
          S.optZSum d o = if oddFz o then -1 else 0 := fun o hodd => by
        cases o with
        | none =>
          have hn : ¬ oddFz none := fun ⟨u, h, _⟩ => by cases h
          simp [optZSum, hn]
        | some u =>
          have hs : S.isOdd u = true := hodd u rfl
          have ho : oddFz (some u) ↔ u ∈ Fz := ⟨fun ⟨u', h, hu'⟩ => by cases h; exact hu', fun hu => ⟨u, rfl, hu⟩⟩
          dsimp only [optZSum]
          rw [hzSum_d u, hs]
          by_cases hu : u ∈ Fz
          · simp [hu, ho.mpr hu]
          · simp [hu, mt ho.mp hu]
      have hwSum_d : ∀ p, S.wSum d p =
          (if S.eqEven p ∈ Fz ∧ ¬ oddFz (S.eqOdd p) then (1 : ℝ)
           else if S.eqEven p ∉ Fz ∧ oddFz (S.eqOdd p) then -1 else 0) := fun p => by
        dsimp only [wSum]
        simp_rw [hd_w]
        by_cases he : S.eqEven p ∈ Fz <;> by_cases ho : oddFz (S.eqOdd p)
        · simp [dw, he, ho]
        · simp [dw, he, ho, Finset.sum_ite_eq']
        · simp [dw, he, ho, Finset.sum_ite_eq']
        · simp [dw, he, ho]
      obtain ⟨u₀, hu₀⟩ := hFz_ne
      have hd_nz : d ≠ 0 := fun h => by
        have hv := congr_fun h (S.zIdx u₀ (sz u₀ hu₀))
        rw [hd_z] at hv
        dsimp only [dz] at hv
        simp only [hu₀, dite_true, ite_true] at hv
        rcases Bool.dichotomy (S.isOdd u₀) with hodd | hodd <;> (rw [hodd] at hv; simp at hv)
      have hd_frac : ∀ r, d r ≠ 0 → 0 < x r ∧ x r < 1 := S.fin_D0_cases
        (fun u s hdr => by
          rw [hd_z] at hdr
          dsimp only [dz] at hdr
          by_cases hu : u ∈ Fz
          · simp only [hu, dite_true] at hdr
            by_cases hs : s = sz u hu
            · exact hs ▸ hsz_frac u hu
            · simp [hs] at hdr
          · simp [hu] at hdr)
        (fun p s hdr => by
          rw [hd_w] at hdr
          dsimp only [dw] at hdr
          by_cases hxor : (S.eqEven p ∈ Fz ∧ ¬ oddFz (S.eqOdd p)) ∨
              (S.eqEven p ∉ Fz ∧ oddFz (S.eqOdd p))
          · simp only [hxor, dite_true] at hdr
            by_cases hs : s = Classical.choose (hw_frac_of_xor p hxor)
            · exact hs ▸ Classical.choose_spec (hw_frac_of_xor p hxor)
            · simp [hs] at hdr
          · simp [hxor] at hdr)
      have hd_bd : ∀ r, d r = 0 ∨ d r = 1 ∨ d r = -1 := S.fin_D0_cases
        (fun u s => by rw [hd_z]; dsimp only [dz]; split_ifs <;> simp)
        (fun p s => by rw [hd_w]; dsimp only [dw]; split_ifs <;> simp)
      have hd_eq : ∀ p, S.zSum d (S.eqEven p) + S.optZSum d (S.eqOdd p) - S.wSum d p = 0 := fun p => by
        rw [hzSum_d, S.hEqEven p, hoptZSum_d_eq (S.eqOdd p) (S.hEqOdd p), hwSum_d]
        by_cases he : S.eqEven p ∈ Fz <;> by_cases ho : oddFz (S.eqOdd p) <;>
          simp [he, ho]
      have hd_ub : ∀ i, (S.zSum d (S.ubEven i) + S.optZSum d (S.ubOdd i) = 0) ∨
          ((S.rhsUb i : ℝ) < S.zSum x (S.ubEven i) + S.optZSum x (S.ubOdd i) ∧
           -2 ≤ S.zSum d (S.ubEven i) + S.optZSum d (S.ubOdd i) ∧
           S.zSum d (S.ubEven i) + S.optZSum d (S.ubOdd i) ≤ 2) := fun i => by
        rw [hzSum_d, S.hUbEven i, hoptZSum_d_eq (S.ubOdd i) (S.hUbOdd i)]
        by_cases he : S.ubEven i ∈ Fz <;> by_cases ho : oddFz (S.ubOdd i)
        · left; simp [he, ho]
        · right
          refine ⟨lt_of_le_of_ne (hx.2.2 i) (fun heq => ?_), by simp [he, ho]; norm_num⟩
          obtain ⟨m2, hm2⟩ := hopt_int (S.ubOdd i) ho
          exact hz_not_int (S.ubEven i) he (S.rhsUb i - m2) (by push_cast; linarith)
        · right
          refine ⟨lt_of_le_of_ne (hx.2.2 i) (fun heq => ?_), by simp [he, ho]; norm_num⟩
          obtain ⟨m1, hm1⟩ := hz_int (S.ubEven i) he
          exact hopt_not_int (S.ubOdd i) ho (S.rhsUb i - m1) (by push_cast; linarith)
        · left; simp [he, ho]
      exact apply_spec_perturbation S x hx hxExt d hd_nz hd_frac hd_bd hd_eq hd_ub

/-- Krein–Milman `0/1` hull representation: `polySet01 = convexHull ℝ binVerts`. -/
theorem polySet01_eq_convexHull_binary (S : BipartiteBinarySpec) :
    S.polySet01 = convexHull ℝ S.binVerts := by
  refine le_antisymm ?_ (convexHull_min (fun _ hx => hx.1) S.convex_polySet01)
  have : LocallyConvexSpace ℝ (Fin S.D0 → ℝ) := NormedSpace.toLocallyConvexSpace
  calc
    S.polySet01 = closure (convexHull ℝ (S.polySet01.extremePoints ℝ)) :=
      (closure_convexHull_extremePoints S.isCompact_polySet01 S.convex_polySet01).symm
    _ ⊆ closure (convexHull ℝ S.binVerts) :=
      closure_mono (convexHull_mono S.extremePoints_polySet01_binary)
    _ = convexHull ℝ S.binVerts :=
      (S.binVerts_finite.isCompact_convexHull ℝ).isClosed.closure_eq

end BipartiteBinarySpec

end BipartiteBinarySection

/-! ## Section 3: Affine Pivot Elimination (`fullDimRep`, `0/1` Vertices) -/

section PivotEliminationSection

namespace BipartiteBinarySpec

def zFullIdx (S : BipartiteBinarySpec) (u : Fin S.nU) (s : Fin S.Kz) : Fin S.Dfull :=
  finSumFinEquiv (Sum.inl (finProdFinEquiv (u, s)))

def wFullIdx (S : BipartiteBinarySpec) (p : Fin S.rC) (s : Fin S.KwRem) : Fin S.Dfull :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (p, s)))

lemma zFullIdx_inj (S : BipartiteBinarySpec) {u₁ u₂ : Fin S.nU} {s₁ s₂ : Fin S.Kz}
    (h : S.zFullIdx u₁ s₁ = S.zFullIdx u₂ s₂) : u₁ = u₂ ∧ s₁ = s₂ := by
  dsimp only [zFullIdx] at h
  have h1 := finSumFinEquiv.injective h
  have h2 := finProdFinEquiv.injective (Sum.inl.inj h1)
  exact ⟨congr_arg Prod.fst h2, congr_arg Prod.snd h2⟩

lemma wFullIdx_inj (S : BipartiteBinarySpec) {p₁ p₂ : Fin S.rC} {s₁ s₂ : Fin S.KwRem}
    (h : S.wFullIdx p₁ s₁ = S.wFullIdx p₂ s₂) : p₁ = p₂ ∧ s₁ = s₂ := by
  dsimp only [wFullIdx] at h
  have h1 := finSumFinEquiv.injective h
  have h2 := finProdFinEquiv.injective (Sum.inr.inj h1)
  exact ⟨congr_arg Prod.fst h2, congr_arg Prod.snd h2⟩

lemma zFullIdx_ne_wFullIdx (S : BipartiteBinarySpec) (u : Fin S.nU) (s₁ : Fin S.Kz)
    (p : Fin S.rC) (s₂ : Fin S.KwRem) : S.zFullIdx u s₁ ≠ S.wFullIdx p s₂ := by
  intro h
  exact Sum.inl_ne_inr (finSumFinEquiv.injective h)

private lemma sum_fin_Dfull (S : BipartiteBinarySpec) (f : Fin S.Dfull → ℝ) :
    (∑ j : Fin S.Dfull, f j) =
      (∑ u : Fin S.nU, ∑ s : Fin S.Kz, f (S.zFullIdx u s)) +
      (∑ p : Fin S.rC, ∑ s : Fin S.KwRem, f (S.wFullIdx p s)) := by
  rw [← Equiv.sum_comp finSumFinEquiv f, Fintype.sum_sum_type]
  congr 1
  · rw [← Equiv.sum_comp finProdFinEquiv (fun x => f (finSumFinEquiv (Sum.inl x))),
      Fintype.sum_prod_type]
    rfl
  · rw [← Equiv.sum_comp finProdFinEquiv (fun y => f (finSumFinEquiv (Sum.inr y))),
      Fintype.sum_prod_type]
    rfl

def zFullSum (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ) (n : Fin S.nU) : ℝ :=
  ∑ s : Fin S.Kz, u (S.zFullIdx n s)

def optZFullSum (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ) : Option (Fin S.nU) → ℝ
  | none => 0
  | some n => S.zFullSum u n

/-- Linear projection dropping the `r_C` pivot coordinates `w_{p, 0}`. -/
def projFull (S : BipartiteBinarySpec) (x : Fin S.D0 → ℝ) : Fin S.Dfull → ℝ := fun j =>
  (finSumFinEquiv.symm j).elim
    (fun a => x (S.zIdx (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2))
    (fun b => x (S.wIdx (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2.succ))

@[simp] lemma projFull_z (S : BipartiteBinarySpec) (x : Fin S.D0 → ℝ) (n : Fin S.nU) (s : Fin S.Kz) :
    S.projFull x (S.zFullIdx n s) = x (S.zIdx n s) := by
  dsimp only [projFull, zFullIdx]
  rw [Equiv.symm_apply_apply, Sum.elim_inl, Equiv.symm_apply_apply]

@[simp] lemma projFull_w (S : BipartiteBinarySpec) (x : Fin S.D0 → ℝ) (p : Fin S.rC) (s : Fin S.KwRem) :
    S.projFull x (S.wFullIdx p s) = x (S.wIdx p s.succ) := by
  dsimp only [projFull, wFullIdx]
  rw [Equiv.symm_apply_apply, Sum.elim_inr, Equiv.symm_apply_apply]

lemma projFull_add (S : BipartiteBinarySpec) (x y : Fin S.D0 → ℝ) :
    S.projFull (x + y) = S.projFull x + S.projFull y := by
  ext j; dsimp only [projFull, Pi.add_apply]; cases finSumFinEquiv.symm j <;> rfl

lemma projFull_smul (S : BipartiteBinarySpec) (c : ℝ) (x : Fin S.D0 → ℝ) :
    S.projFull (c • x) = c • S.projFull x := by
  ext j; dsimp only [projFull, Pi.smul_apply, smul_eq_mul]; cases finSumFinEquiv.symm j <;> rfl

/-- Affine lift restoring each pivot `w_{p, 0}` from `u ∈ ℝ^{D_full}`. -/
def liftFull (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ) : Fin S.D0 → ℝ := fun r =>
  (finSumFinEquiv.symm r).elim
    (fun a => u (S.zFullIdx (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2))
    (fun b =>
      let p := (finProdFinEquiv.symm b).1
      Fin.cases
        (S.zFullSum u (S.eqEven p) + S.optZFullSum u (S.eqOdd p) - (S.rhsEq p : ℝ) -
          ∑ j : Fin S.KwRem, u (S.wFullIdx p j))
        (fun s => u (S.wFullIdx p s))
        (finProdFinEquiv.symm b).2)

@[simp] lemma liftFull_z (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ) (n : Fin S.nU) (s : Fin S.Kz) :
    S.liftFull u (S.zIdx n s) = u (S.zFullIdx n s) := by
  dsimp only [liftFull, zIdx]
  rw [Equiv.symm_apply_apply, Sum.elim_inl, Equiv.symm_apply_apply]

@[simp] lemma liftFull_w_succ (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ)
    (p : Fin S.rC) (s : Fin S.KwRem) :
    S.liftFull u (S.wIdx p s.succ) = u (S.wFullIdx p s) := by
  dsimp only [liftFull, wIdx]
  rw [Equiv.symm_apply_apply, Sum.elim_inr, Equiv.symm_apply_apply]
  rfl

lemma liftFull_w_zero (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ) (p : Fin S.rC) :
    S.liftFull u (S.wIdx p 0) =
      S.zFullSum u (S.eqEven p) + S.optZFullSum u (S.eqOdd p) - (S.rhsEq p : ℝ) -
        ∑ j : Fin S.KwRem, u (S.wFullIdx p j) := by
  dsimp only [liftFull, wIdx]
  rw [Equiv.symm_apply_apply, Sum.elim_inr, Equiv.symm_apply_apply]
  rfl

lemma projFull_liftFull (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ) :
    S.projFull (S.liftFull u) = u := by
  ext j
  have hj : j = finSumFinEquiv (finSumFinEquiv.symm j) := (finSumFinEquiv.apply_symm_apply j).symm
  rw [hj]
  rcases finSumFinEquiv.symm j with a | b
  · have ha : a = finProdFinEquiv (finProdFinEquiv.symm a) := (finProdFinEquiv.apply_symm_apply a).symm
    rw [ha]; exact S.projFull_z (S.liftFull u) _ _ |>.trans (S.liftFull_z u _ _)
  · have hb : b = finProdFinEquiv (finProdFinEquiv.symm b) := (finProdFinEquiv.apply_symm_apply b).symm
    rw [hb]; exact S.projFull_w (S.liftFull u) _ _ |>.trans (S.liftFull_w_succ u _ _)

lemma liftFull_projFull_of_mem (S : BipartiteBinarySpec) (x : Fin S.D0 → ℝ) (hx : x ∈ S.polySet01) :
    S.liftFull (S.projFull x) = x := by
  ext r
  refine S.fin_D0_cases (P := fun r => S.liftFull (S.projFull x) r = x r)
    (fun n s => by rw [S.liftFull_z, S.projFull_z]) (fun p s => ?_) r
  cases s using Fin.cases with
  | zero =>
    rw [liftFull_w_zero]
    have hz : ∀ n, S.zFullSum (S.projFull x) n = S.zSum x n := fun n => by
      dsimp only [zFullSum, zSum]; simp [projFull_z]
    have ho : S.optZFullSum (S.projFull x) (S.eqOdd p) = S.optZSum x (S.eqOdd p) := by
      cases S.eqOdd p <;> simp [optZFullSum, optZSum, hz]
    have hsum_w : S.wSum x p = x (S.wIdx p 0) + ∑ j : Fin S.KwRem, x (S.wIdx p j.succ) :=
      Fin.sum_univ_succ fun k => x (S.wIdx p k)
    have hrem : (∑ j : Fin S.KwRem, S.projFull x (S.wFullIdx p j)) =
        ∑ j : Fin S.KwRem, x (S.wIdx p j.succ) := by
      refine Finset.sum_congr rfl fun j _ => projFull_w S x p j
    have hxp := hx.2.1 p
    rw [hz, ho, hrem]
    linarith
  | succ s => simp [liftFull_w_succ, projFull_w]

lemma zSum_liftFull (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ) (n : Fin S.nU) :
    S.zSum (S.liftFull u) n = S.zFullSum u n := by
  simp only [zSum, zFullSum, liftFull_z]

lemma optZSum_liftFull (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ) (o : Option (Fin S.nU)) :
    S.optZSum (S.liftFull u) o = S.optZFullSum u o := by
  cases o <;> simp [optZSum, optZFullSum, zSum_liftFull]

lemma wSum_liftFull (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ) (p : Fin S.rC) :
    S.wSum (S.liftFull u) p =
      S.zFullSum u (S.eqEven p) + S.optZFullSum u (S.eqOdd p) - (S.rhsEq p : ℝ) := by
  dsimp only [wSum]
  rw [Fin.sum_univ_succ, liftFull_w_zero]
  have hrem : (∑ j : Fin S.KwRem, S.liftFull u (S.wIdx p j.succ)) =
      ∑ j : Fin S.KwRem, u (S.wFullIdx p j) :=
    Finset.sum_congr rfl fun j _ => S.liftFull_w_succ u p j
  rw [hrem]
  ring

/-- Affine linear coefficients `liftCoeff S r j`, `liftConst S r` representing `liftFull S u r`. -/
def liftCoeff (S : BipartiteBinarySpec) (r : Fin S.D0) (j : Fin S.Dfull) : ℝ :=
  (finSumFinEquiv.symm r).elim
    (fun a => if j = S.zFullIdx (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 then 1 else 0)
    (fun b =>
      let p₀ := (finProdFinEquiv.symm b).1
      Fin.cases
        ((finSumFinEquiv.symm j).elim
          (fun aj =>
            let n := (finProdFinEquiv.symm aj).1
            (if n = S.eqEven p₀ then (1 : ℝ) else 0) +
            (if S.eqOdd p₀ = some n then 1 else 0))
          (fun bj => if (finProdFinEquiv.symm bj).1 = p₀ then -1 else 0))
        (fun s₀ => if j = S.wFullIdx p₀ s₀ then 1 else 0)
        (finProdFinEquiv.symm b).2)

def liftConst (S : BipartiteBinarySpec) (r : Fin S.D0) : ℝ :=
  (finSumFinEquiv.symm r).elim (fun _ => 0) fun b =>
    let p₀ := (finProdFinEquiv.symm b).1
    Fin.cases (-(S.rhsEq p₀ : ℝ)) (fun _ => 0) (finProdFinEquiv.symm b).2

private lemma sum_evenOdd_zFull (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ)
    (nEven : Fin S.nU) (nOdd : Option (Fin S.nU)) :
    (∑ n : Fin S.nU, ∑ s : Fin S.Kz,
      ((if n = nEven then (1 : ℝ) else 0) + (if nOdd = some n then 1 else 0)) * u (S.zFullIdx n s)) =
    S.zFullSum u nEven + S.optZFullSum u nOdd := by
  have hstep : ∀ n : Fin S.nU, (∑ s : Fin S.Kz,
      ((if n = nEven then (1 : ℝ) else 0) + (if nOdd = some n then 1 else 0)) * u (S.zFullIdx n s)) =
      (if n = nEven then S.zFullSum u n else 0) + (if nOdd = some n then S.zFullSum u n else 0) := by
    intro n
    by_cases h1 : n = nEven
    · subst h1
      by_cases h2 : nOdd = some n
      · simp only [h2, ite_true, zFullSum]
        simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
      · simp [h2, zFullSum]
    · by_cases h2 : nOdd = some n <;> simp [h1, h2, zFullSum]
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  cases ho : nOdd with
  | none =>
    have hn : ∀ n : Fin S.nU, (none : Option (Fin S.nU)) ≠ some n := fun _ h => by cases h
    simp [optZFullSum, hn]
  | some u₀ =>
    have heq : (∑ n : Fin S.nU, if some u₀ = some n then S.zFullSum u n else 0) =
        S.zFullSum u u₀ := by
      calc
        (∑ n : Fin S.nU, if some u₀ = some n then S.zFullSum u n else 0)
          = ∑ n : Fin S.nU, if n = u₀ then S.zFullSum u n else 0 :=
              Finset.sum_congr rfl fun n _ => by
                by_cases h : n = u₀
                · simp [h]
                · have hne : u₀ ≠ n := fun h' => h h'.symm
                  simp [h, hne]
        _ = S.zFullSum u u₀ := by simp [Finset.sum_ite_eq']
    rw [heq]; rfl

lemma liftFull_eq_affine (S : BipartiteBinarySpec) (u : Fin S.Dfull → ℝ) :
    ∀ r : Fin S.D0, S.liftConst r + ∑ j : Fin S.Dfull, S.liftCoeff r j * u j = S.liftFull u r := by
  refine S.fin_D0_cases (fun n₀ s₀ => ?_) (fun p₀ s₀ => ?_)
  · have hc0 : S.liftConst (S.zIdx n₀ s₀) = 0 := by
      dsimp only [liftConst, zIdx]; rw [Equiv.symm_apply_apply]; rfl
    have hcoeff : ∀ j, S.liftCoeff (S.zIdx n₀ s₀) j = if j = S.zFullIdx n₀ s₀ then 1 else 0 := by
      intro j
      dsimp only [liftCoeff, zIdx]
      rw [Equiv.symm_apply_apply, Sum.elim_inl, Equiv.symm_apply_apply]
    simp_rw [hcoeff]
    simp [hc0, Finset.sum_ite_eq']
  · cases s₀ using Fin.cases with
    | zero =>
      have hw : finSumFinEquiv.symm (S.wIdx p₀ 0) = Sum.inr (finProdFinEquiv (p₀, 0)) := by
        simp [wIdx]
      have hc0 : S.liftConst (S.wIdx p₀ 0) = -(S.rhsEq p₀ : ℝ) := by
        dsimp only [liftConst]
        rw [hw, Sum.elim_inr, Equiv.symm_apply_apply]; rfl
      have hcoeff_z : ∀ n s, S.liftCoeff (S.wIdx p₀ 0) (S.zFullIdx n s) =
          (if n = S.eqEven p₀ then (1 : ℝ) else 0) + (if S.eqOdd p₀ = some n then 1 else 0) := by
        intro n s
        have hz : finSumFinEquiv.symm (S.zFullIdx n s) = Sum.inl (finProdFinEquiv (n, s)) := by
          simp [zFullIdx]
        dsimp only [liftCoeff]
        rw [hw, Sum.elim_inr, Equiv.symm_apply_apply, Fin.cases_zero, hz, Sum.elim_inl,
          Equiv.symm_apply_apply]
      have hcoeff_w : ∀ p s, S.liftCoeff (S.wIdx p₀ 0) (S.wFullIdx p s) =
          if p = p₀ then -1 else 0 := by
        intro p s
        have hw' : finSumFinEquiv.symm (S.wFullIdx p s) = Sum.inr (finProdFinEquiv (p, s)) := by
          simp [wFullIdx]
        dsimp only [liftCoeff]
        rw [hw, Sum.elim_inr, Equiv.symm_apply_apply, Fin.cases_zero, hw', Sum.elim_inr,
          Equiv.symm_apply_apply]
      rw [hc0, sum_fin_Dfull S, liftFull_w_zero]
      simp_rw [hcoeff_z, hcoeff_w]
      have hw_part : (∑ p : Fin S.rC, ∑ s : Fin S.KwRem,
          (if p = p₀ then (-1 : ℝ) else 0) * u (S.wFullIdx p s)) =
          -∑ j : Fin S.KwRem, u (S.wFullIdx p₀ j) := by
        have hstep : ∀ p : Fin S.rC, (∑ s : Fin S.KwRem,
            (if p = p₀ then (-1 : ℝ) else 0) * u (S.wFullIdx p s)) =
            if p = p₀ then -∑ j : Fin S.KwRem, u (S.wFullIdx p₀ j) else 0 := fun p => by
          by_cases hp : p = p₀
          · subst hp; simp [Finset.sum_neg_distrib]
          · simp [hp]
        simp_rw [hstep, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [sum_evenOdd_zFull S u (S.eqEven p₀) (S.eqOdd p₀), hw_part]
      ring
    | succ s =>
      have hc0 : S.liftConst (S.wIdx p₀ s.succ) = 0 := by
        dsimp only [liftConst, wIdx]
        rw [Equiv.symm_apply_apply, Sum.elim_inr, Equiv.symm_apply_apply]; rfl
      have hcoeff : ∀ j, S.liftCoeff (S.wIdx p₀ s.succ) j = if j = S.wFullIdx p₀ s then 1 else 0 := by
        intro j
        dsimp only [liftCoeff, wIdx]
        rw [Equiv.symm_apply_apply, Sum.elim_inr, Equiv.symm_apply_apply]; rfl
      simp_rw [hcoeff]
      simp [hc0, Finset.sum_ite_eq', liftFull_w_succ]

/-- Canonical binary vertex code `{ b : Fin D_0 → Bool // (if b r then 1 else 0) ∈ polySet01 }`. -/
abbrev BinCode (S : BipartiteBinarySpec) :=
  { c : Fin S.D0 → Bool // (fun r => if c r then (1 : ℝ) else 0) ∈ S.polySet01 }

open Classical in
noncomputable instance instFintypeBinCode (S : BipartiteBinarySpec) : Fintype S.BinCode :=
  inferInstance

lemma nonempty_binCode_of_binVerts (S : BipartiteBinarySpec) (hne : S.binVerts.Nonempty) :
    Nonempty S.BinCode := by
  rcases hne with ⟨x, hx, hx01⟩
  refine ⟨⟨fun r => decide (x r = 1), ?_⟩⟩
  have heq : (fun r => if decide (x r = 1) then (1 : ℝ) else 0) = x := by
    ext r
    rcases hx01 r with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [heq]; exact hx

private def fullDimEdgeCoeff (S : BipartiteBinarySpec) (ei : Fin S.I) (j : Fin S.Dfull) : ℝ :=
  (finSumFinEquiv.symm j).elim
    (fun aj =>
      let n := (finProdFinEquiv.symm aj).1;
      -((if n = S.ubEven ei then (1 : ℝ) else 0) + (if S.ubOdd ei = some n then 1 else 0)))
    (fun _ => 0)

private lemma fullDimEdgeRow_eval (S : BipartiteBinarySpec) (ei : Fin S.I) (u : Fin S.Dfull → ℝ) :
    (∑ j : Fin S.Dfull, S.fullDimEdgeCoeff ei j * u j) =
      -(S.zFullSum u (S.ubEven ei) + S.optZFullSum u (S.ubOdd ei)) := by
  rw [sum_fin_Dfull S]
  have hw0 : (∑ p : Fin S.rC, ∑ s : Fin S.KwRem,
      S.fullDimEdgeCoeff ei (S.wFullIdx p s) * u (S.wFullIdx p s)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => ?_
    dsimp only [fullDimEdgeCoeff, wFullIdx]
    rw [Equiv.symm_apply_apply]; simp
  have hz_eq : (∑ n : Fin S.nU, ∑ s : Fin S.Kz,
      S.fullDimEdgeCoeff ei (S.zFullIdx n s) * u (S.zFullIdx n s)) =
      -(∑ n : Fin S.nU, ∑ s : Fin S.Kz,
        ((if n = S.ubEven ei then (1 : ℝ) else 0) + (if S.ubOdd ei = some n then 1 else 0)) *
        u (S.zFullIdx n s)) := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    dsimp only [fullDimEdgeCoeff, zFullIdx]
    rw [Equiv.symm_apply_apply, Sum.elim_inl, Equiv.symm_apply_apply]
    ring
  rw [hw0, add_zero, hz_eq, sum_evenOdd_zFull S u (S.ubEven ei) (S.ubOdd ei)]

/-- Linear helper for applying `projFull` over a `Finset` weighted sum. -/
private lemma projFull_finset_sum {ι : Type*} (S : BipartiteBinarySpec) (s : Finset ι)
    (w : ι → ℝ) (g : ι → Fin S.D0 → ℝ) :
    S.projFull (∑ v ∈ s, w v • g v) = ∑ v ∈ s, w v • S.projFull (g v) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext j; dsimp only [projFull]; cases finSumFinEquiv.symm j <;> simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, projFull_add, projFull_smul, ih, Finset.sum_insert ha]

/-- Full-dimensional pivot-eliminated polytope `Q_{01}^{full} ⊆ ℝ^{D_full}` with `I + 2 D_0` rows. -/
noncomputable def fullDimRep (S : BipartiteBinarySpec) (hne : S.binVerts.Nonempty) :
    PolytopeRep S.Dfull (S.I + 2 * S.D0) (Fintype.card S.BinCode) where
  A i j := (finSumFinEquiv.symm i).elim
    (fun ei => S.fullDimEdgeCoeff ei j)
    (fun k =>
      let r : Fin S.D0 := ⟨k.val / 2, by have := k.isLt; omega⟩
      if k.val % 2 = 0 then -S.liftCoeff r j else S.liftCoeff r j)
  b i := (finSumFinEquiv.symm i).elim
    (fun ei => -(S.rhsUb ei : ℝ))
    (fun k =>
      let r : Fin S.D0 := ⟨k.val / 2, by have := k.isLt; omega⟩
      if k.val % 2 = 0 then S.liftConst r else 1 - S.liftConst r)
  vert v :=
    have : Nonempty S.BinCode := S.nonempty_binCode_of_binVerts hne
    let c := ((Fintype.equivFin S.BinCode).symm v).1
    S.projFull fun r => if c r then 1 else 0
  nonempty_V := by
    have : Nonempty S.BinCode := S.nonempty_binCode_of_binVerts hne
    exact Fintype.card_pos
  hset := by
    classical
    have : Nonempty S.BinCode := S.nonempty_binCode_of_binVerts hne
    let eV := Fintype.equivFin S.BinCode
    let vertD0 : Fin (Fintype.card S.BinCode) → Fin S.D0 → ℝ := fun v r =>
      if (eV.symm v).1 r then 1 else 0
    have hbinRange : S.binVerts = Set.range vertD0 := by
      ext x
      constructor
      · rintro ⟨hx, hx01⟩
        let c : S.BinCode := ⟨fun r => decide (x r = 1), by
          have heq : (fun r => if decide (x r = 1) then (1 : ℝ) else 0) = x := by
            ext r; rcases hx01 r with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [heq]; exact hx⟩
        refine ⟨eV c, ?_⟩
        ext r
        dsimp only [vertD0, c]
        rw [Equiv.symm_apply_apply]
        rcases hx01 r with h0 | h1
        · simp [h0]
        · simp [h1]
      · rintro ⟨v, rfl⟩
        exact ⟨(eV.symm v).2, fun r => by dsimp only [vertD0]; split_ifs <;> simp⟩
    have hineq_iff : ∀ u : Fin S.Dfull → ℝ,
        (∀ i : Fin (S.I + 2 * S.D0), (∑ j : Fin S.Dfull,
          (finSumFinEquiv.symm i).elim
            (fun ei => S.fullDimEdgeCoeff ei j)
            (fun k =>
              let r : Fin S.D0 := ⟨k.val / 2, by have := k.isLt; omega⟩
              if k.val % 2 = 0 then -S.liftCoeff r j else S.liftCoeff r j) * u j) ≤
          (finSumFinEquiv.symm i).elim (fun ei => -(S.rhsUb ei : ℝ))
            (fun k =>
              let r : Fin S.D0 := ⟨k.val / 2, by have := k.isLt; omega⟩
              if k.val % 2 = 0 then S.liftConst r else 1 - S.liftConst r)) ↔
        S.liftFull u ∈ S.polySet01 := by
      intro u
      have hbox_iff : (∀ k : Fin (2 * S.D0), (∑ j : Fin S.Dfull,
            (if k.val % 2 = 0 then -S.liftCoeff ⟨k.val / 2, by have := k.isLt; omega⟩ j
              else S.liftCoeff ⟨k.val / 2, by have := k.isLt; omega⟩ j) * u j) ≤
            (if k.val % 2 = 0 then S.liftConst ⟨k.val / 2, by have := k.isLt; omega⟩
              else 1 - S.liftConst ⟨k.val / 2, by have := k.isLt; omega⟩)) ↔
          ∀ r : Fin S.D0, 0 ≤ S.liftFull u r ∧ S.liftFull u r ≤ 1 := by
        constructor
        · intro hk r
          have h0 := hk ⟨2 * r.val, by omega⟩
          have h1 := hk ⟨2 * r.val + 1, by omega⟩
          have hdiv0 : (⟨(2 * r.val) / 2, by have := r.isLt; omega⟩ : Fin S.D0) = r := by
            ext; simp
          have hdiv1 : (⟨(2 * r.val + 1) / 2, by have := r.isLt; omega⟩ : Fin S.D0) = r := by
            ext; simp; omega
          have hmod0 : (2 * r.val) % 2 = 0 := by omega
          have hmod1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
          simp only [hdiv0, hmod0, ite_true] at h0
          simp only [hdiv1, hmod1, ite_false] at h1
          have haff := S.liftFull_eq_affine u r
          simp only [neg_mul, Finset.sum_neg_distrib] at h0
          exact ⟨by linarith, by linarith⟩
        · intro hr k
          have hk01 := hr ⟨k.val / 2, by have := k.isLt; omega⟩
          have haff := S.liftFull_eq_affine u ⟨k.val / 2, by have := k.isLt; omega⟩
          by_cases hm : k.val % 2 = 0
          · simp only [hm, ite_true, neg_mul, Finset.sum_neg_distrib]
            linarith
          · simp only [hm, ite_false]
            linarith
      constructor
      · intro hi
        refine ⟨hbox_iff.mp fun k => ?_, fun p => ?_, fun ei => ?_⟩
        · have h := hi (finSumFinEquiv (Sum.inr k))
          simpa using h
        · rw [S.zSum_liftFull, S.optZSum_liftFull, S.wSum_liftFull]; ring
        · have h := hi (finSumFinEquiv (Sum.inl ei))
          simp only [Equiv.symm_apply_apply, Sum.elim_inl, S.fullDimEdgeRow_eval ei u] at h
          rw [S.zSum_liftFull, S.optZSum_liftFull]
          linarith
      · rintro ⟨hbox, _, hub⟩ i
        have hi : i = finSumFinEquiv (finSumFinEquiv.symm i) := (finSumFinEquiv.apply_symm_apply i).symm
        rw [hi]
        rcases finSumFinEquiv.symm i with ei | k
        · simp only [Equiv.symm_apply_apply, Sum.elim_inl, S.fullDimEdgeRow_eval ei u]
          have hu_ei := hub ei
          rw [S.zSum_liftFull, S.optZSum_liftFull] at hu_ei
          linarith
        · simp only [Equiv.symm_apply_apply, Sum.elim_inr]
          exact hbox_iff.mpr hbox k
    ext u
    rw [Set.mem_ofPred_eq, hineq_iff u]
    constructor
    · intro hu_mem
      have hconv : S.liftFull u ∈ convexHull ℝ S.binVerts := S.polySet01_eq_convexHull_binary ▸ hu_mem
      rw [hbinRange, convexHull_range_eq_exists_affineCombination] at hconv
      rcases hconv with ⟨s, w, hw0, hw1, hcomb⟩
      rw [Finset.affineCombination_eq_linear_combination s vertD0 w hw1] at hcomb
      have hu_eq : u = ∑ v ∈ s, w v • S.projFull (vertD0 v) := by
        calc
          u = S.projFull (S.liftFull u) := (S.projFull_liftFull u).symm
          _ = S.projFull (∑ v ∈ s, w v • vertD0 v) := by rw [hcomb]
          _ = ∑ v ∈ s, w v • S.projFull (vertD0 v) := S.projFull_finset_sum s w vertD0
      rw [convexHull_range_eq_exists_affineCombination]
      refine ⟨s, w, hw0, hw1, ?_⟩
      change s.affineCombination ℝ (fun v => S.projFull (vertD0 v)) w = u
      rw [Finset.affineCombination_eq_linear_combination s (fun v => S.projFull (vertD0 v)) w hw1,
        ← hu_eq]
    · intro hu_hull
      rw [convexHull_range_eq_exists_affineCombination] at hu_hull
      rcases hu_hull with ⟨s, w, hw0, hw1, hu_comb⟩
      have hx_mem : (∑ v ∈ s, w v • vertD0 v) ∈ convexHull ℝ S.binVerts := by
        rw [hbinRange, convexHull_range_eq_exists_affineCombination]
        exact ⟨s, w, hw0, hw1, Finset.affineCombination_eq_linear_combination s vertD0 w hw1⟩
      have hlift_poly : (∑ v ∈ s, w v • vertD0 v) ∈ S.polySet01 := by
        rw [S.polySet01_eq_convexHull_binary]; exact hx_mem
      have hproj : S.projFull (∑ v ∈ s, w v • vertD0 v) = u := by
        rw [S.projFull_finset_sum s w vertD0]
        change s.affineCombination ℝ (fun v => S.projFull (vertD0 v)) w = u at hu_comb
        rw [Finset.affineCombination_eq_linear_combination s (fun v => S.projFull (vertD0 v)) w hw1]
          at hu_comb
        exact hu_comb
      have hlt_eq : S.liftFull u = ∑ v ∈ s, w v • vertD0 v := by
        rw [← hproj]
        exact S.liftFull_projFull_of_mem _ hlift_poly
      exact hlt_eq ▸ hlift_poly

lemma fullDimRep_verts_01 (S : BipartiteBinarySpec) (hne : S.binVerts.Nonempty) :
    ∀ v j, (S.fullDimRep hne).vert v j = 0 ∨ (S.fullDimRep hne).vert v j = 1 := by
  intro v j
  dsimp only [fullDimRep, projFull]
  cases finSumFinEquiv.symm j with
  | inl a => dsimp only [Sum.elim_inl]; split_ifs <;> simp
  | inr b => dsimp only [Sum.elim_inr]; split_ifs <;> simp

lemma fullDimRep_edgeSlack_eq (S : BipartiteBinarySpec) (hne : S.binVerts.Nonempty)
    (u : Fin S.Dfull → ℝ) (ei : Fin S.I) :
    (S.fullDimRep hne).b (finSumFinEquiv (Sum.inl ei)) -
        ∑ j, (S.fullDimRep hne).A (finSumFinEquiv (Sum.inl ei)) j * u j =
      S.zFullSum u (S.ubEven ei) + S.optZFullSum u (S.ubOdd ei) - (S.rhsUb ei : ℝ) := by
  dsimp only [fullDimRep]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, S.fullDimEdgeRow_eval ei u]
  ring

lemma fullDimRep_cubeSlack_eq (S : BipartiteBinarySpec) (hne : S.binVerts.Nonempty)
    (u : Fin S.Dfull → ℝ) (k : Fin (2 * S.D0)) :
    let r : Fin S.D0 := ⟨k.val / 2, by have := k.isLt; omega⟩
    (S.fullDimRep hne).b (finSumFinEquiv (Sum.inr k)) -
        ∑ j, (S.fullDimRep hne).A (finSumFinEquiv (Sum.inr k)) j * u j =
      if k.val % 2 = 0 then S.liftFull u r else 1 - S.liftFull u r := by
  intro r
  dsimp only [fullDimRep]
  simp only [Equiv.symm_apply_apply, Sum.elim_inr]
  have haff := S.liftFull_eq_affine u r
  by_cases hm : k.val % 2 = 0
  · simp only [hm, ite_true, neg_mul, Finset.sum_neg_distrib]
    linarith
  · simp only [hm, ite_false]
    linarith

lemma fullDimRep_cubeSlack_01 (S : BipartiteBinarySpec) (hne : S.binVerts.Nonempty)
    (v : Fin (Fintype.card S.BinCode)) (k : Fin (2 * S.D0)) :
    slackMatrix (S.fullDimRep hne) (finSumFinEquiv (Sum.inr k)) v = 0 ∨
      slackMatrix (S.fullDimRep hne) (finSumFinEquiv (Sum.inr k)) v = 1 := by
  have : Nonempty S.BinCode := S.nonempty_binCode_of_binVerts hne
  let eV := Fintype.equivFin S.BinCode
  let x : Fin S.D0 → ℝ := fun r => if (eV.symm v).1 r then 1 else 0
  have hx : x ∈ S.polySet01 := (eV.symm v).2
  have hv_lift : S.liftFull ((S.fullDimRep hne).vert v) = x :=
    S.liftFull_projFull_of_mem x hx
  have hslack := S.fullDimRep_cubeSlack_eq hne ((S.fullDimRep hne).vert v) k
  change slackMatrix (S.fullDimRep hne) (finSumFinEquiv (Sum.inr k)) v = _ at hslack
  rw [hv_lift] at hslack
  rw [hslack]
  by_cases hm : k.val % 2 = 0 <;>
    by_cases hc : (eV.symm v).1 ⟨k.val / 2, by have := k.isLt; omega⟩ = true
  · simp [hm, hc, x]
  · simp [hm, hc, x]
  · simp [hm, hc, x]
  · simp [hm, hc, x]

end BipartiteBinarySpec

end PivotEliminationSection

/-! ## Section 4: Geometric `cubeWedgedPolytope`, Full-Dim Irredundancy & Theorem A1 -/

section CubeWedgeTransferSection

private lemma sum_prod_bool_weights :
    ∀ (k : ℕ) (p : Fin k → ℝ),
      (∑ τ : Fin k → Bool, ∏ f : Fin k, (if τ f then p f else 1 - p f)) = 1 := by
  intro k
  induction k with
  | zero =>
    intro p
    have h1 : ∀ τ : Fin 0 → Bool, (∏ f : Fin 0, (if τ f then p f else 1 - p f)) = 1 :=
      fun _ => Finset.prod_empty
    simp_rw [h1]; simp
  | succ k ih =>
    intro p
    let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun τ => (τ 0, fun f => τ f.succ)
        left_inv := fun ⟨b, τ'⟩ => Prod.ext rfl (funext fun f => by simp)
        right_inv := fun τ => funext fun f => Fin.cases rfl (fun _ => rfl) f }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hstep : ∀ b : Bool, (∑ τ' : Fin k → Bool, ∏ f : Fin (k + 1),
        (if e (b, τ') f then p f else 1 - p f)) = (if b then p 0 else 1 - p 0) := fun b => by
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.mul_sum, ih (fun f => p f.succ), mul_one]
    simp_rw [hstep, Fintype.sum_bool]; simp

private lemma sum_prod_bool_weights_coord :
    ∀ (k : ℕ) (p : Fin k → ℝ) (f₀ : Fin k),
      (∑ τ : Fin k → Bool, (if τ f₀ then (1 : ℝ) else 0) *
        ∏ f : Fin k, (if τ f then p f else 1 - p f)) = p f₀ := by
  intro k
  induction k with
  | zero => intro p f₀; exact f₀.elim0
  | succ k ih =>
    intro p f₀
    let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun τ => (τ 0, fun f => τ f.succ)
        left_inv := fun ⟨b, τ'⟩ => Prod.ext rfl (funext fun f => by simp)
        right_inv := fun τ => funext fun f => Fin.cases rfl (fun _ => rfl) f }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Fin.cases ?_ (fun j => ?_) f₀
    · have hstep : ∀ b : Bool, (∑ τ' : Fin k → Bool, (if e (b, τ') 0 then (1 : ℝ) else 0) *
          ∏ f : Fin (k + 1), (if e (b, τ') f then p f else 1 - p f)) =
          (if b then (1 : ℝ) else 0) * (if b then p 0 else 1 - p 0) := fun b => by
        simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ]
        simp_rw [← mul_assoc, ← Finset.mul_sum, sum_prod_bool_weights k (fun f => p f.succ), mul_one]
      simp_rw [hstep, Fintype.sum_bool]; simp
    · have hstep : ∀ b : Bool, (∑ τ' : Fin k → Bool, (if e (b, τ') j.succ then (1 : ℝ) else 0) *
          ∏ f : Fin (k + 1), (if e (b, τ') f then p f else 1 - p f)) =
          (if b then p 0 else 1 - p 0) * p j.succ := fun b => by
        simp only [e, Equiv.coe_fn_mk, Fin.cons_succ, Fin.prod_univ_succ, Fin.cons_zero]
        have hre : ∀ τ' : Fin k → Bool,
            (if τ' j then (1 : ℝ) else 0) * ((if b then p 0 else 1 - p 0) *
              ∏ f : Fin k, (if τ' f then p f.succ else 1 - p f.succ)) =
            (if b then p 0 else 1 - p 0) * ((if τ' j then (1 : ℝ) else 0) *
              ∏ f : Fin k, (if τ' f then p f.succ else 1 - p f.succ)) := fun _ => by ring
        simp_rw [hre, ← Finset.mul_sum, ih (fun f => p f.succ) j]
      simp_rw [hstep, Fintype.sum_bool]
      simp [sub_eq_add_neg]; ring

/-- Slack of the `f`-th cube inequality on `P : PolytopeRep d (I + k) V` at `u`. -/
def cubeSlack {d I k V : ℕ} (P : PolytopeRep d (I + k) V) (f : Fin k) (u : Fin d → ℝ) : ℝ :=
  P.b (finSumFinEquiv (Sum.inr f)) - ∑ j : Fin d, P.A (finSumFinEquiv (Sum.inr f)) j * u j

/-- Edge-row submatrix of `slackMatrix P` restricted to the first `I` rows. -/
def edgeRowsSlack {d I k V : ℕ} (P : PolytopeRep d (I + k) V) : Matrix (Fin I) (Fin V) ℝ :=
  fun r v => slackMatrix P (finSumFinEquiv (Sum.inl r)) v

lemma edgeRowsSlack_nonneg {d I k V : ℕ} (P : PolytopeRep d (I + k) V) :
    ∀ r v, 0 ≤ edgeRowsSlack P r v := fun _ _ => slackMatrix_nonneg P _ _

lemma cubeSlack_vert_nonneg {d I k V : ℕ} (P : PolytopeRep d (I + k) V) :
    ∀ f v, 0 ≤ cubeSlack P f (P.vert v) := fun f v =>
  sub_nonneg.mpr (P.vert_mem v (finSumFinEquiv (Sum.inr f)))

private def mkPairVec {d k : ℕ} (u : Fin d → ℝ) (ζ : Fin k → ℝ) : Fin (d + k) → ℝ :=
  fun j => (finSumFinEquiv.symm j).elim u ζ

private lemma mkPairVec_eta {d k : ℕ} (x : Fin (d + k) → ℝ) :
    x = mkPairVec (fun j₀ => x (finSumFinEquiv (Sum.inl j₀)))
      (fun f => x (finSumFinEquiv (Sum.inr f))) := by
  ext j
  have hj := (finSumFinEquiv.apply_symm_apply j).symm
  rw [hj]
  rcases finSumFinEquiv.symm j with j₀ | f <;> simp [mkPairVec]

private lemma sum_elim_dot {d k : ℕ} (g₀ : Fin d → ℝ) (g₁ : Fin k → ℝ) (u : Fin d → ℝ) (ζ : Fin k → ℝ) :
    (∑ j : Fin (d + k), (finSumFinEquiv.symm j).elim g₀ g₁ * mkPairVec u ζ j) =
      (∑ j₀ : Fin d, g₀ j₀ * u j₀) + (∑ f : Fin k, g₁ f * ζ f) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [mkPairVec]

private lemma dot_eq_sum_vert {d V : ℕ} (vert : Fin V → Fin d → ℝ) (u : Fin d → ℝ)
    (lam : Fin V → ℝ) (hlamu : ∀ j, u j = ∑ v, lam v * vert v j) (a : Fin d → ℝ) :
    (∑ j : Fin d, a j * u j) = ∑ v : Fin V, lam v * ∑ j : Fin d, a j * vert v j := by
  simp_rw [hlamu, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring

private lemma exists_pos_of_sum_one {ι : Type*} [Fintype ι] (lam : ι → ℝ)
    (h1 : ∑ i, lam i = 1) : ∃ i, 0 < lam i := by
  by_contra hno
  push Not at hno
  have hle : ∑ i, lam i ≤ 0 := Finset.sum_nonpos fun i _ => hno i
  linarith

private def wedgeIdx {k : ℕ} (m : Fin (2 * k)) : Fin k :=
  ⟨m.val / 2, by have := m.isLt; omega⟩

private def cubeWedgeRowEquiv (I k : ℕ) : Fin (I + 2 * k) ≃ Fin I ⊕ (Fin k × Bool) where
  toFun i := (finSumFinEquiv.symm i).elim Sum.inl
    (fun m => Sum.inr (wedgeIdx m, decide (m.val % 2 ≠ 0)))
  invFun y := match y with
    | Sum.inl r => finSumFinEquiv (Sum.inl r)
    | Sum.inr (f, false) => finSumFinEquiv (Sum.inr ⟨2 * f.val, by have := f.isLt; omega⟩)
    | Sum.inr (f, true) => finSumFinEquiv (Sum.inr ⟨2 * f.val + 1, by have := f.isLt; omega⟩)
  left_inv i := by
    rcases h : finSumFinEquiv.symm i with r | m
    · dsimp only; rw [h, Sum.elim_inl]; exact ((Equiv.symm_apply_eq finSumFinEquiv).mp h).symm
    · dsimp only; rw [h, Sum.elim_inr]
      have hm := m.isLt
      by_cases hp : m.val % 2 = 0
      · simp only [hp, ne_eq, not_true_eq_false, decide_false]
        have heq : (⟨2 * (wedgeIdx m).val, by have := (wedgeIdx m).isLt; omega⟩ : Fin (2 * k)) = m := by
          ext; dsimp [wedgeIdx]; omega
        rw [heq]; exact ((Equiv.symm_apply_eq finSumFinEquiv).mp h).symm
      · simp only [hp, ne_eq, not_false_eq_true, decide_true]
        have heq : (⟨2 * (wedgeIdx m).val + 1, by have := (wedgeIdx m).isLt; omega⟩ : Fin (2 * k)) = m := by
          ext; dsimp [wedgeIdx]; omega
        rw [heq]; exact ((Equiv.symm_apply_eq finSumFinEquiv).mp h).symm
  right_inv y := by
    rcases y with r | ⟨f, b⟩
    · simp
    · have hf := f.isLt
      cases b <;> dsimp only <;> rw [Equiv.symm_apply_apply, Sum.elim_inr]
      · simp [wedgeIdx]
      · simp [wedgeIdx, Fin.ext_iff]; omega

/-- Geometric `k`-fold cube-wedged lift `\widehat{P} ⊆ ℝ^{d + k}` with `I + 2k` inequalities. -/
noncomputable def cubeWedgedPolytope {d I k V : ℕ} (P : PolytopeRep d (I + k) V) :
    PolytopeRep (d + k) (I + 2 * k) (Fintype.card (Fin V × (Fin k → Bool))) where
  A i j := (finSumFinEquiv.symm i).elim
    (fun r => (finSumFinEquiv.symm j).elim (fun j₀ => P.A (finSumFinEquiv (Sum.inl r)) j₀) (fun _ => 0))
    (fun m =>
      if m.val % 2 = 0 then
        (finSumFinEquiv.symm j).elim (fun _ => 0) (fun f' => if f' = wedgeIdx m then -1 else 0)
      else
        (finSumFinEquiv.symm j).elim (fun j₀ => P.A (finSumFinEquiv (Sum.inr (wedgeIdx m))) j₀)
          (fun f' => if f' = wedgeIdx m then 1 else 0))
  b i := (finSumFinEquiv.symm i).elim
    (fun r => P.b (finSumFinEquiv (Sum.inl r)))
    (fun m => if m.val % 2 = 0 then 0 else P.b (finSumFinEquiv (Sum.inr (wedgeIdx m))))
  vert c :=
    let eC := Fintype.equivFin (Fin V × (Fin k → Bool))
    let q := eC.symm c
    mkPairVec (P.vert q.1) (fun f => if q.2 f then cubeSlack P f (P.vert q.1) else 0)
  nonempty_V := by
    have : Nonempty (Fin V) := Fin.pos_iff_nonempty.mp P.nonempty_V
    exact Fintype.card_pos
  hset := by
    have : Nonempty (Fin V) := Fin.pos_iff_nonempty.mp P.nonempty_V
    let eC := Fintype.equivFin (Fin V × (Fin k → Bool))
    let vertFn : Fin (Fintype.card (Fin V × (Fin k → Bool))) → Fin (d + k) → ℝ := fun c =>
      let q := eC.symm c
      mkPairVec (P.vert q.1) (fun f => if q.2 f then cubeSlack P f (P.vert q.1) else 0)
    have hrow_inl : ∀ (u : Fin d → ℝ) (ζ : Fin k → ℝ) (r : Fin I),
        (∑ j, (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl r))).elim
          (fun r' => (finSumFinEquiv.symm j).elim
            (fun j₀ => P.A (finSumFinEquiv (Sum.inl r')) j₀) (fun _ => 0))
          (fun m =>
            if m.val % 2 = 0 then
              (finSumFinEquiv.symm j).elim (fun _ => 0) (fun f' => if f' = wedgeIdx m then -1 else 0)
            else
              (finSumFinEquiv.symm j).elim (fun j₀ => P.A (finSumFinEquiv (Sum.inr (wedgeIdx m))) j₀)
                (fun f' => if f' = wedgeIdx m then 1 else 0)) * mkPairVec u ζ j) =
        ∑ j₀, P.A (finSumFinEquiv (Sum.inl r)) j₀ * u j₀ := fun u ζ r => by
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, sum_elim_dot, zero_mul, Finset.sum_const_zero,
        add_zero]
    have hrow_inr : ∀ (u : Fin d → ℝ) (ζ : Fin k → ℝ) (m : Fin (2 * k)),
        (∑ j, (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr m))).elim
          (fun r' => (finSumFinEquiv.symm j).elim
            (fun j₀ => P.A (finSumFinEquiv (Sum.inl r')) j₀) (fun _ => 0))
          (fun m' =>
            if m'.val % 2 = 0 then (finSumFinEquiv.symm j).elim (fun _ => 0) (fun f' => if f' = wedgeIdx m' then -1 else 0)
            else (finSumFinEquiv.symm j).elim (fun j₀ => P.A (finSumFinEquiv (Sum.inr (wedgeIdx m'))) j₀)
              (fun f' => if f' = wedgeIdx m' then 1 else 0)) * mkPairVec u ζ j) =
        (if m.val % 2 = 0 then -ζ (wedgeIdx m)
         else (∑ j₀, P.A (finSumFinEquiv (Sum.inr (wedgeIdx m))) j₀ * u j₀) + ζ (wedgeIdx m)) := fun u ζ m => by
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      by_cases hm : m.val % 2 = 0
      · simp [hm, sum_elim_dot]
      · simp [hm, sum_elim_dot]
    ext x
    constructor
    · intro hx
      let u : Fin d → ℝ := fun j₀ => x (finSumFinEquiv (Sum.inl j₀))
      let ζ : Fin k → ℝ := fun f => x (finSumFinEquiv (Sum.inr f))
      have hx_pair : x = mkPairVec u ζ := mkPairVec_eta x
      have hlo : ∀ f : Fin k, 0 ≤ ζ f := fun f => by
        have hf := hx (finSumFinEquiv (Sum.inr ⟨2 * f.val, by have := f.isLt; omega⟩))
        rw [hx_pair, hrow_inr] at hf
        have hd : wedgeIdx (⟨2 * f.val, by have := f.isLt; omega⟩ : Fin (2 * k)) = f := by
          ext; simp [wedgeIdx]
        have hm : (2 * f.val) % 2 = 0 := by omega
        simp only [Equiv.symm_apply_apply, Sum.elim_inr, hd, hm, ite_true] at hf; linarith
      have hhi : ∀ f : Fin k, (∑ j₀, P.A (finSumFinEquiv (Sum.inr f)) j₀ * u j₀) + ζ f ≤
          P.b (finSumFinEquiv (Sum.inr f)) := fun f => by
        have hf := hx (finSumFinEquiv (Sum.inr ⟨2 * f.val + 1, by have := f.isLt; omega⟩))
        rw [hx_pair, hrow_inr] at hf
        have hd : wedgeIdx (⟨2 * f.val + 1, by have := f.isLt; omega⟩ : Fin (2 * k)) = f := by
          ext; simp [wedgeIdx]; omega
        have hm : (2 * f.val + 1) % 2 ≠ 0 := by omega
        simp only [Equiv.symm_apply_apply, Sum.elim_inr, hd, hm, ite_false] at hf; exact hf
      have hu_poly : u ∈ P.polySet := fun i => by
        have hi := (finSumFinEquiv.apply_symm_apply i).symm
        rw [hi]
        cases finSumFinEquiv.symm i with
        | inl r =>
          have hr := hx (finSumFinEquiv (Sum.inl r))
          rw [hx_pair, hrow_inl] at hr
          simpa using hr
        | inr f => linarith [hlo f, hhi f]
      obtain ⟨lam, hlam0, hlam1, hlamu⟩ := (P.mem_polySet_iff_weights u).mp hu_poly
      let p : Fin k → ℝ := fun f => if cubeSlack P f u = 0 then 0 else ζ f / cubeSlack P f u
      have hp01 : ∀ f, 0 ≤ p f ∧ p f ≤ 1 := fun f => by
        have hζ_le : ζ f ≤ cubeSlack P f u := by dsimp only [cubeSlack]; linarith [hhi f]
        by_cases hσ : cubeSlack P f u = 0
        · simp [p, hσ]
        · have hpos : 0 < cubeSlack P f u := lt_of_le_of_ne (le_trans (hlo f) hζ_le) (Ne.symm hσ)
          simp only [p, hσ, ite_false]
          exact ⟨div_nonneg (hlo f) hpos.le, (div_le_one hpos).mpr hζ_le⟩
      have hp_mul : ∀ f, p f * cubeSlack P f u = ζ f := fun f => by
        have hζ_le : ζ f ≤ cubeSlack P f u := by dsimp only [cubeSlack]; linarith [hhi f]
        by_cases hσ : cubeSlack P f u = 0
        · have hζ0 : ζ f = 0 := by linarith [hlo f]
          simp [p, hσ, hζ0]
        · simp [p, hσ, div_mul_cancel₀ _ hσ]
      have hslack_avg : ∀ f : Fin k,
          (∑ v : Fin V, lam v * cubeSlack P f (P.vert v)) = cubeSlack P f u := fun f => by
        calc (∑ v, lam v * cubeSlack P f (P.vert v))
            = (∑ v, lam v * P.b (finSumFinEquiv (Sum.inr f))) -
                ∑ v, lam v * ∑ j₀, P.A (finSumFinEquiv (Sum.inr f)) j₀ * P.vert v j₀ := by
              simp_rw [cubeSlack, mul_sub, Finset.sum_sub_distrib]
          _ = P.b (finSumFinEquiv (Sum.inr f)) -
                ∑ j₀, P.A (finSumFinEquiv (Sum.inr f)) j₀ * u j₀ := by
              rw [← Finset.sum_mul, hlam1, one_mul,
                ← dot_eq_sum_vert P.vert u lam hlamu (P.A (finSumFinEquiv (Sum.inr f)))]
          _ = cubeSlack P f u := rfl
      let w : Fin (Fintype.card (Fin V × (Fin k → Bool))) → ℝ := fun c =>
        let q := eC.symm c; lam q.1 * ∏ f : Fin k, (if q.2 f then p f else 1 - p f)
      have hw0 : ∀ c, 0 ≤ w c := fun c =>
        mul_nonneg (hlam0 _) (Finset.prod_nonneg fun f _ => by
          split_ifs
          · exact (hp01 f).1
          · linarith [(hp01 f).2])
      have hw1 : ∑ c, w c = 1 := by
        dsimp only [w]
        rw [← Equiv.sum_comp eC, Fintype.sum_prod_type]
        simp_rw [Equiv.symm_apply_apply, ← Finset.mul_sum, sum_prod_bool_weights k p, mul_one, hlam1]
      have hw_comb : ∑ c, w c • vertFn c = x := by
        ext j
        have hj := (finSumFinEquiv.apply_symm_apply j).symm
        rw [hj]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, vertFn]
        rw [← Equiv.sum_comp eC, Fintype.sum_prod_type]
        cases finSumFinEquiv.symm j with
        | inl j₀ =>
          have hinner : ∀ v : Fin V, (∑ τ : Fin k → Bool,
              (lam v * ∏ f, (if τ f then p f else 1 - p f)) * P.vert v j₀) = lam v * P.vert v j₀ :=
            fun v => by
              calc (∑ τ : Fin k → Bool, (lam v * ∏ f, (if τ f then p f else 1 - p f)) * P.vert v j₀)
                  = (lam v * P.vert v j₀) * ∑ τ : Fin k → Bool, ∏ f : Fin k, (if τ f then p f else 1 - p f) := by
                    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring
                _ = lam v * P.vert v j₀ := by rw [sum_prod_bool_weights k p, mul_one]
          simp only [Equiv.symm_apply_apply, mkPairVec, Sum.elim_inl, hinner]
          exact (hlamu j₀).symm
        | inr f₀ =>
          have hinner : ∀ v : Fin V, (∑ τ : Fin k → Bool,
              (lam v * ∏ f, (if τ f then p f else 1 - p f)) *
                (if τ f₀ then cubeSlack P f₀ (P.vert v) else 0)) =
              (lam v * cubeSlack P f₀ (P.vert v)) * p f₀ := fun v => by
            calc (∑ τ : Fin k → Bool, (lam v * ∏ f, (if τ f then p f else 1 - p f)) *
                  (if τ f₀ then cubeSlack P f₀ (P.vert v) else 0))
                = (lam v * cubeSlack P f₀ (P.vert v)) *
                    ∑ τ : Fin k → Bool, (if τ f₀ then (1 : ℝ) else 0) * ∏ f : Fin k, (if τ f then p f else 1 - p f) := by
                  simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by
                    by_cases hτ : τ f₀
                    · simp [hτ]; ring
                    · simp [hτ]
              _ = (lam v * cubeSlack P f₀ (P.vert v)) * p f₀ := by
                  rw [sum_prod_bool_weights_coord k p f₀]
          simp only [Equiv.symm_apply_apply, mkPairVec, Sum.elim_inr, hinner, ← Finset.sum_mul,
            hslack_avg f₀, mul_comm (cubeSlack P f₀ u) (p f₀), hp_mul f₀]
          rfl
      exact mem_convexHull_of_exists_fintype w vertFn hw0 hw1 (fun c => ⟨c, rfl⟩) hw_comb
    · intro hx
      refine convexHull_min ?_ ?_ hx
      · rintro _ ⟨c, rfl⟩ i
        have hi := (finSumFinEquiv.apply_symm_apply i).symm
        rw [hi]
        let q := eC.symm c
        cases finSumFinEquiv.symm i with
        | inl r =>
          dsimp only; rw [hrow_inl, Equiv.symm_apply_apply, Sum.elim_inl]
          exact P.vert_mem q.1 (finSumFinEquiv (Sum.inl r))
        | inr m =>
          have hσ := cubeSlack_vert_nonneg P (wedgeIdx m) q.1
          dsimp only; rw [hrow_inr, Equiv.symm_apply_apply, Sum.elim_inr]
          dsimp only [q, eC] at hσ ⊢
          by_cases hm : m.val % 2 = 0
          · by_cases hq : ((Fintype.equivFin (Fin V × (Fin k → Bool))).symm c).2 (wedgeIdx m) = true <;>
              simp [hm, hq, hσ]
          · have hle := P.vert_mem ((Fintype.equivFin (Fin V × (Fin k → Bool))).symm c).1
              (finSumFinEquiv (Sum.inr (wedgeIdx m)))
            by_cases hq : ((Fintype.equivFin (Fin V × (Fin k → Bool))).symm c).2 (wedgeIdx m) = true
            · dsimp only [cubeSlack]; simp [hm, hq]
            · dsimp only [cubeSlack] at hle ⊢; simp [hm, hq] at hle ⊢; linarith [hle]
      · intro a ha b hb u v hu hv huv i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
        calc (∑ j, _ * (u * a j + v * b j))
            = u * (∑ j, _ * a j) + v * (∑ j, _ * b j) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ u * _ + v * _ :=
              add_le_add (mul_le_mul_of_nonneg_left (ha i) hu) (mul_le_mul_of_nonneg_left (hb i) hv)
          _ = _ := by rw [← add_mul, huv, one_mul]

private lemma cubeWedgedPolytope_eval_row {d I k V : ℕ} (P : PolytopeRep d (I + k) V)
    (u : Fin d → ℝ) (ζ : Fin k → ℝ) :
    (∀ r : Fin I, ∑ j, (cubeWedgedPolytope P).A (finSumFinEquiv (Sum.inl r)) j * mkPairVec u ζ j =
      ∑ j₀, P.A (finSumFinEquiv (Sum.inl r)) j₀ * u j₀) ∧
    (∀ m : Fin (2 * k), ∑ j, (cubeWedgedPolytope P).A (finSumFinEquiv (Sum.inr m)) j * mkPairVec u ζ j =
      if m.val % 2 = 0 then -ζ (wedgeIdx m)
      else (∑ j₀, P.A (finSumFinEquiv (Sum.inr (wedgeIdx m))) j₀ * u j₀) + ζ (wedgeIdx m)) := by
  constructor
  · intro r; dsimp only [cubeWedgedPolytope]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, sum_elim_dot, zero_mul, Finset.sum_const_zero,
      add_zero]
  · intro m; dsimp only [cubeWedgedPolytope]
    simp only [Equiv.symm_apply_apply, Sum.elim_inr]
    by_cases hm : m.val % 2 = 0
    · simp [hm, sum_elim_dot]
    · simp [hm, sum_elim_dot]

lemma cubeWedgedPolytope_verts_01 {d I k V : ℕ} (P : PolytopeRep d (I + k) V)
    (hV01 : ∀ v j₀, P.vert v j₀ = 0 ∨ P.vert v j₀ = 1)
    (hσ01 : ∀ f v, cubeSlack P f (P.vert v) = 0 ∨ cubeSlack P f (P.vert v) = 1) :
    ∀ c j, (cubeWedgedPolytope P).vert c j = 0 ∨ (cubeWedgedPolytope P).vert c j = 1 := by
  intro c j
  dsimp only [cubeWedgedPolytope, mkPairVec]
  rcases finSumFinEquiv.symm j with j₀ | f
  · exact hV01 _ j₀
  · simp only [Sum.elim_inr]
    split_ifs
    · exact hσ01 f _
    · exact Or.inl rfl

/-- Exact matrix equivalence identifying `slackMatrix (cubeWedgedPolytope P)` with
    `iterWedgeMatrix (edgeRowsSlack P) (fun f v => cubeSlack P f (P.vert v))`. -/
lemma cubeWedgedPolytope_slack_equiv {d I k V : ℕ} (P : PolytopeRep d (I + k) V) :
    slackMatrix (cubeWedgedPolytope P) =
      (iterWedgeMatrix (edgeRowsSlack P) (fun f v => cubeSlack P f (P.vert v))).submatrix
        (cubeWedgeRowEquiv I k)
        ((Fintype.equivFin (Fin V × (Fin k → Bool))).symm :
          Fin (Fintype.card (Fin V × (Fin k → Bool))) → Fin V × (Fin k → Bool)) := by
  let eC := Fintype.equivFin (Fin V × (Fin k → Bool))
  ext i c
  rw [Matrix.submatrix_apply]
  let ζc : Fin k → ℝ := fun f => if (eC.symm c).2 f then cubeSlack P f (P.vert (eC.symm c).1) else 0
  have hvert : (cubeWedgedPolytope P).vert c = mkPairVec (P.vert (eC.symm c).1) ζc := rfl
  have heval := cubeWedgedPolytope_eval_row P (P.vert (eC.symm c).1) ζc
  have hi := (finSumFinEquiv.apply_symm_apply i).symm
  rw [hi]
  rcases finSumFinEquiv.symm i with r | m
  · dsimp only [slackMatrix]; rw [hvert, heval.1 r]
    have hrow : cubeWedgeRowEquiv I k (finSumFinEquiv (Sum.inl r)) = Sum.inl r := by
      simp [cubeWedgeRowEquiv]
    have hb : (cubeWedgedPolytope P).b (finSumFinEquiv (Sum.inl r)) =
        P.b (finSumFinEquiv (Sum.inl r)) := by
      dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inl]
    rw [hrow, hb]
    rfl
  · dsimp only [slackMatrix]; rw [hvert, heval.2 m]
    have hrow : cubeWedgeRowEquiv I k (finSumFinEquiv (Sum.inr m)) =
        Sum.inr (wedgeIdx m, decide (m.val % 2 ≠ 0)) := by
      simp [cubeWedgeRowEquiv]
    rw [hrow]
    have hb : (cubeWedgedPolytope P).b (finSumFinEquiv (Sum.inr m)) =
        if m.val % 2 = 0 then 0 else P.b (finSumFinEquiv (Sum.inr (wedgeIdx m))) := by
      dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inr]
    rw [hb]
    by_cases hm : m.val % 2 = 0
    · have hd : decide (m.val % 2 ≠ 0) = false := decide_eq_false (not_not.mpr hm)
      rw [hd]; simp only [hm, ite_true, iterWedgeMatrix, neg_neg, zero_sub]; rfl
    · have hd : decide (m.val % 2 ≠ 0) = true := decide_eq_true hm
      rw [hd]; simp only [hm, ite_false, iterWedgeMatrix]
      dsimp only [ζc, eC, cubeSlack]
      by_cases h : ((Fintype.equivFin (Fin V × (Fin k → Bool))).symm c).2 (wedgeIdx m) = true <;>
        simp [h]

/-- Strict interiority witness: every inequality is strictly slack at `u₀`. -/
def HasStrictInterior {d I V : ℕ} (P : PolytopeRep d I V) : Prop :=
  ∃ u₀ : Fin d → ℝ, ∀ i : Fin I, ∑ j : Fin d, P.A i j * u₀ j < P.b i

/-- Single-tight witness for row `i`: `u ∈ P.polySet` hits equality on `i` and strict `<` elsewhere. -/
def HasSingleTightWitness {d I V : ℕ} (P : PolytopeRep d I V) (i : Fin I) : Prop :=
  ∃ u ∈ P.polySet, (P.b i - ∑ j : Fin d, P.A i j * u j = 0) ∧
    ∀ i' ≠ i, 0 < P.b i' - ∑ j : Fin d, P.A i' j * u j

/-- Strict interiority implies `P.polySet` spans the full ambient space `ℝ^d`. -/
theorem full_dim_of_strict_interior {d I V : ℕ} (P : PolytopeRep d I V)
    (hInt : HasStrictInterior P) :
    Module.finrank ℝ (vectorSpan ℝ P.polySet) = d := by
  obtain ⟨u₀, hu₀⟩ := hInt
  have hu₀_mem : u₀ ∈ P.polySet := fun i => (hu₀ i).le
  let B := Pi.basisFun ℝ (Fin d)
  have htop : (⊤ : Submodule ℝ (Fin d → ℝ)) ≤ vectorSpan ℝ P.polySet := by
    rw [← B.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    let g : Fin I → ℝ := fun i => (P.b i - ∑ c, P.A i c * u₀ c) / (|P.A i j| + 1)
    let ε : ℝ := if hI : (Finset.univ : Finset (Fin I)).Nonempty then
      (Finset.univ : Finset (Fin I)).inf' hI g else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with hI
      · rw [Finset.lt_inf'_iff]; intro i _
        exact div_pos (sub_pos.mpr (hu₀ i)) (by positivity)
      · norm_num
    have hε_mem : u₀ + ε • B j ∈ P.polySet := fun i => by
      have hne : (Finset.univ : Finset (Fin I)).Nonempty := ⟨i, Finset.mem_univ i⟩
      have hε_le : ε ≤ g i := by
        dsimp only [ε]; split_ifs
        exact Finset.inf'_le g (Finset.mem_univ i)
      have hmul : ε * (|P.A i j| + 1) ≤ P.b i - ∑ c, P.A i c * u₀ c :=
        (le_div_iff₀ (by positivity)).mp hε_le
      have hA_le : P.A i j ≤ |P.A i j| + 1 := by linarith [le_abs_self (P.A i j)]
      have hB_dot : (∑ c : Fin d, P.A i c * B j c) = P.A i j := by
        simp [B, Pi.basisFun_apply, Pi.single_apply, mul_ite]
      have hlin : (∑ c : Fin d, P.A i c * (u₀ c + ε * B j c)) =
          (∑ c, P.A i c * u₀ c) + ε * P.A i j := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (P.A i _), ← Finset.mul_sum, hB_dot]
      rw [show (∑ c, P.A i c * (u₀ + ε • B j) c) = ∑ c, P.A i c * (u₀ c + ε * B j c) from rfl, hlin]
      linarith [mul_le_mul_of_nonneg_left hA_le hε_pos.le]
    have hvsub : (ε • B j) ∈ vectorSpan ℝ P.polySet := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hε_mem hu₀_mem
    simpa [inv_smul_smul₀ hε_pos.ne'] using (vectorSpan ℝ P.polySet).smul_mem ε⁻¹ hvsub
  rw [eq_top_iff.mpr htop, finrank_top, Module.finrank_fin_fun]

/-- Single-tight witness + strict interior certifies row `i` is irredundant and distinct
    from every other face `i' ≠ i`. -/
lemma facet_irredundant_of_single_tight_and_interior {d I V : ℕ} (P : PolytopeRep d I V)
    (hInt : HasStrictInterior P) {i : Fin I} (hw : HasSingleTightWitness P i) :
    (∃ u_out : Fin d → ℝ,
      (∀ i' ≠ i, ∑ j : Fin d, P.A i' j * u_out j ≤ P.b i') ∧
      P.b i < ∑ j : Fin d, P.A i j * u_out j) ∧
    (∀ i' ≠ i, {u ∈ P.polySet | ∑ j, P.A i j * u j = P.b i} ≠
      {u ∈ P.polySet | ∑ j, P.A i' j * u j = P.b i'}) := by
  obtain ⟨u₀, hu₀⟩ := hInt
  obtain ⟨u₁, hu₁_mem, htight, hother⟩ := hw
  constructor
  · let Sother := Finset.univ.erase i
    let g : Fin I → ℝ := fun i' =>
      (P.b i' - ∑ j, P.A i' j * u₁ j) / (P.b i' - ∑ j, P.A i' j * u₀ j)
    let t : ℝ := if hne : Sother.Nonempty then Sother.inf' hne g else 1
    have ht_pos : 0 < t := by
      dsimp only [t]
      split_ifs with hne
      · rw [Finset.lt_inf'_iff]; intro i' hi'
        exact div_pos (hother i' (Finset.mem_erase.mp hi').1) (sub_pos.mpr (hu₀ i'))
      · norm_num
    have hlin : ∀ r : Fin I, (∑ j, P.A r j * (u₁ + t • (u₁ - u₀)) j) =
        (1 + t) * (∑ j, P.A r j * u₁ j) - t * (∑ j, P.A r j * u₀ j) := fun r => by
      have hterm : ∀ j, P.A r j * (u₁ + t • (u₁ - u₀)) j =
          (1 + t) * (P.A r j * u₁ j) - t * (P.A r j * u₀ j) := fun j => by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    refine ⟨u₁ + t • (u₁ - u₀), ?_, ?_⟩
    · intro i' hne'
      have ht_le : t ≤ g i' := by
        dsimp only [t]; split_ifs with hne
        · exact Finset.inf'_le g (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ i'⟩)
        · exact False.elim (hne ⟨i', Finset.mem_erase.mpr ⟨hne', Finset.mem_univ i'⟩⟩)
      have hden : 0 < P.b i' - ∑ j, P.A i' j * u₀ j := sub_pos.mpr (hu₀ i')
      have hmul : t * (P.b i' - ∑ j, P.A i' j * u₀ j) ≤ P.b i' - ∑ j, P.A i' j * u₁ j :=
        (le_div_iff₀ hden).mp ht_le
      have hpos1 : 0 ≤ P.b i' - ∑ j, P.A i' j * u₁ j := (hother i' hne').le
      rw [hlin i']; nlinarith
    · rw [hlin i]; nlinarith [hu₀ i]
  · intro i' hne' heq
    have hmem1 : u₁ ∈ {u ∈ P.polySet | ∑ j, P.A i j * u j = P.b i} := ⟨hu₁_mem, by linarith⟩
    rw [heq] at hmem1
    linarith [hother i' hne', hmem1.2]

/-- Single-tight witness at `i` immediately gives Property (*) against every other row `i' ≠ i`. -/
lemma property_star_of_single_tight {d I V : ℕ} (P : PolytopeRep d I V) {i : Fin I}
    (hw : HasSingleTightWitness P i) :
    ∀ i' ≠ i, ∃ v : Fin V, slackMatrix P i v = 0 ∧ 0 < slackMatrix P i' v := by
  intro i' hne
  obtain ⟨u, hu_mem, htight, hother⟩ := hw
  obtain ⟨lam, hlam0, hlam1, hlamu⟩ := (P.mem_polySet_iff_weights u).mp hu_mem
  have havg : ∀ r : Fin I, (∑ v : Fin V, lam v * slackMatrix P r v) = P.b r - ∑ j, P.A r j * u j :=
    fun r => by
      simp_rw [slackMatrix, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam1, one_mul,
        ← dot_eq_sum_vert P.vert u lam hlamu (P.A r)]
  have hsum_pos : 0 < ∑ v : Fin V, lam v * slackMatrix P i' v := by rw [havg i']; exact hother i' hne
  have hex : ∃ v, 0 < lam v * slackMatrix P i' v := by
    by_contra hnone; push Not at hnone
    have hle0 : (∑ v : Fin V, lam v * slackMatrix P i' v) ≤ 0 := Finset.sum_nonpos fun v _ => hnone v
    linarith
  obtain ⟨v, hv_pos⟩ := hex
  have hlamv_pos : 0 < lam v := by
    by_contra hno
    have h0 : lam v = 0 := le_antisymm (not_lt.mp hno) (hlam0 v)
    simp [h0] at hv_pos
  have hslack_pos : 0 < slackMatrix P i' v := by
    by_contra hno
    have h0 : slackMatrix P i' v = 0 := le_antisymm (not_lt.mp hno) (slackMatrix_nonneg P i' v)
    simp [h0] at hv_pos
  have hsum0 : (∑ w : Fin V, lam w * slackMatrix P i w) = 0 := by rw [havg i, htight]
  have hterm0 : lam v * slackMatrix P i v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
      mul_nonneg (hlam0 w) (slackMatrix_nonneg P i w)).mp hsum0 v (Finset.mem_univ v)
  exact ⟨v, (mul_eq_zero.mp hterm0).resolve_left hlamv_pos.ne', hslack_pos⟩

lemma cubeWedgedPolytope_strict_interior {d I k V : ℕ} (P : PolytopeRep d (I + k) V)
    (hInt : HasStrictInterior P) :
    HasStrictInterior (cubeWedgedPolytope P) := by
  obtain ⟨u₀, hu₀⟩ := hInt
  let ζ₀ : Fin k → ℝ := fun f => (1 / 2 : ℝ) * cubeSlack P f u₀
  refine ⟨mkPairVec u₀ ζ₀, fun i => ?_⟩
  have heval := cubeWedgedPolytope_eval_row P u₀ ζ₀
  have hi := (finSumFinEquiv.apply_symm_apply i).symm
  rw [hi]
  rcases finSumFinEquiv.symm i with r | m
  · rw [heval.1 r]; dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inl]
    exact hu₀ (finSumFinEquiv (Sum.inl r))
  · rw [heval.2 m]; dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inr]
    have hσ := sub_pos.mpr (hu₀ (finSumFinEquiv (Sum.inr (wedgeIdx m))))
    by_cases hm : m.val % 2 = 0 <;> simp only [hm, ite_true, ite_false] <;>
      dsimp only [ζ₀, cubeSlack] at hσ ⊢ <;> linarith

lemma cubeWedgedPolytope_all_single_tight {d I k V : ℕ} (P : PolytopeRep d (I + k) V)
    (hInt : HasStrictInterior P)
    (hEdge : ∀ r : Fin I, HasSingleTightWitness P (finSumFinEquiv (Sum.inl r))) :
    ∀ i : Fin (I + 2 * k), HasSingleTightWitness (cubeWedgedPolytope P) i := by
  intro i
  obtain ⟨u₀, hu₀⟩ := hInt
  have hσ0 : ∀ f : Fin k, 0 < cubeSlack P f u₀ := fun f => sub_pos.mpr (hu₀ (finSumFinEquiv (Sum.inr f)))
  cases hi : finSumFinEquiv.symm i with
  | inl r₀ =>
    obtain ⟨u₁, hu₁_mem, htight, hother⟩ := hEdge r₀
    let ζ₁ : Fin k → ℝ := fun f => (1 / 2 : ℝ) * cubeSlack P f u₁
    let z₁ := mkPairVec u₁ ζ₁
    have heval := cubeWedgedPolytope_eval_row P u₁ ζ₁
    have hz₁_mem : z₁ ∈ (cubeWedgedPolytope P).polySet := fun i' => by
      have hi' := (finSumFinEquiv.apply_symm_apply i').symm
      rw [hi']
      rcases finSumFinEquiv.symm i' with r' | m'
      · rw [heval.1 r']; dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inl]
        exact hu₁_mem (finSumFinEquiv (Sum.inl r'))
      · rw [heval.2 m']; dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inr]
        have hσ1 : 0 ≤ cubeSlack P (wedgeIdx m') u₁ :=
          sub_nonneg.mpr (hu₁_mem (finSumFinEquiv (Sum.inr (wedgeIdx m'))))
        by_cases hm' : m'.val % 2 = 0 <;> simp only [hm', ite_true, ite_false] <;>
          dsimp only [ζ₁, cubeSlack] at hσ1 ⊢ <;> linarith
    refine ⟨z₁, hz₁_mem, ?_, ?_⟩
    · have hi_eq : i = finSumFinEquiv (Sum.inl r₀) := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      rw [hi_eq, heval.1 r₀]
      dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inl]; exact htight
    · intro i' hne'
      have hi' := (finSumFinEquiv.apply_symm_apply i').symm
      rw [hi']
      rcases hi's : finSumFinEquiv.symm i' with r' | m'
      · rw [heval.1 r']; dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inl]
        apply hother; intro heq; apply hne'; apply finSumFinEquiv.symm.injective
        rw [hi, hi's]; exact congrArg Sum.inl (Sum.inl.inj (finSumFinEquiv.injective heq))
      · rw [heval.2 m']; dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inr]
        have hσ_pos : 0 < cubeSlack P (wedgeIdx m') u₁ :=
          hother _ (fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h))
        by_cases hm' : m'.val % 2 = 0 <;> simp only [hm', ite_true, ite_false] <;>
          dsimp only [ζ₁, cubeSlack] at hσ_pos ⊢ <;> linarith
  | inr m₀ =>
    let f₀ : Fin k := wedgeIdx m₀
    let val₀ : ℝ := if m₀.val % 2 = 0 then 0 else cubeSlack P f₀ u₀
    let ζ₁ : Fin k → ℝ := fun f => if f = f₀ then val₀ else (1 / 2 : ℝ) * cubeSlack P f u₀
    let z₁ := mkPairVec u₀ ζ₁
    have heval := cubeWedgedPolytope_eval_row P u₀ ζ₁
    have hz₁_mem : z₁ ∈ (cubeWedgedPolytope P).polySet := fun i' => by
      have hi' := (finSumFinEquiv.apply_symm_apply i').symm
      rw [hi']
      rcases finSumFinEquiv.symm i' with r' | m'
      · rw [heval.1 r']; dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inl]
        exact (hu₀ _).le
      · rw [heval.2 m']; dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inr]
        have hσ0f := hσ0 f₀; have hσ0f' := hσ0 (wedgeIdx m')
        dsimp only [ζ₁, val₀, cubeSlack] at hσ0f hσ0f' ⊢
        by_cases hm' : m'.val % 2 = 0 <;> by_cases hff : wedgeIdx m' = f₀ <;>
          by_cases hm₀ : m₀.val % 2 = 0 <;>
          simp only [hm', hm₀, hff, ite_true, ite_false]
        all_goals linarith
    refine ⟨z₁, hz₁_mem, ?_, ?_⟩
    · have hi_eq : i = finSumFinEquiv (Sum.inr m₀) := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      rw [hi_eq, heval.2 m₀]; dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inr]
      by_cases hm₀ : m₀.val % 2 = 0 <;> simp [hm₀, ζ₁, val₀, f₀, cubeSlack]
    · intro i' hne'
      have hi' := (finSumFinEquiv.apply_symm_apply i').symm
      rw [hi']
      rcases hi's : finSumFinEquiv.symm i' with r' | m'
      · rw [heval.1 r']; dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inl]
        exact sub_pos.mpr (hu₀ _)
      · rw [heval.2 m']; dsimp only [cubeWedgedPolytope]; rw [Equiv.symm_apply_apply, Sum.elim_inr]
        have hσ0f := hσ0 f₀; have hσ0f' := hσ0 (wedgeIdx m')
        dsimp only [ζ₁, val₀, cubeSlack] at hσ0f hσ0f' ⊢
        by_cases hff : wedgeIdx m' = f₀
        · have hm_ne : m'.val % 2 ≠ m₀.val % 2 := by
            intro hmod; apply hne'; apply finSumFinEquiv.symm.injective; rw [hi, hi's]
            congr 1; ext; have := congrArg Fin.val hff; dsimp [wedgeIdx, f₀] at this; omega
          by_cases hm' : m'.val % 2 = 0
          · have hm₀ : m₀.val % 2 ≠ 0 := by omega
            simp only [hm', hm₀, hff, ite_true, ite_false]; linarith
          · have hm₀ : m₀.val % 2 = 0 := by omega
            simp only [hm', hm₀, hff, ite_true, ite_false]; linarith
        · by_cases hm' : m'.val % 2 = 0 <;> by_cases hm₀ : m₀.val % 2 = 0 <;>
            simp only [hm', hm₀, hff, ite_true, ite_false] <;> linarith

private lemma cubeSlack_pos_of_interior {d I k V : ℕ} (P : PolytopeRep d (I + k) V)
    (hInt : HasStrictInterior P) :
    ∀ f : Fin k, ∃ v : Fin V, 0 < cubeSlack P f (P.vert v) := fun f => by
  obtain ⟨u₀, hu₀⟩ := hInt
  obtain ⟨lam, hlam0, hlam1, hlamu⟩ := (P.mem_polySet_iff_weights u₀).mp (fun i => (hu₀ i).le)
  have heq : (∑ v : Fin V, lam v * cubeSlack P f (P.vert v)) = cubeSlack P f u₀ := by
    simp_rw [cubeSlack, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam1, one_mul,
      ← dot_eq_sum_vert P.vert u₀ lam hlamu (P.A (finSumFinEquiv (Sum.inr f)))]
  have hsum : 0 < ∑ v : Fin V, lam v * cubeSlack P f (P.vert v) := by
    rw [heq]; exact sub_pos.mpr (hu₀ (finSumFinEquiv (Sum.inr f)))
  by_contra hnone; push Not at hnone
  have hle0 : (∑ v : Fin V, lam v * cubeSlack P f (P.vert v)) ≤ 0 :=
    Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (hlam0 v) (hnone v)
  linarith

private lemma tight_vert_of_witness {d I V : ℕ} (Q : PolytopeRep d I V) {i : Fin I}
    (hw : HasSingleTightWitness Q i) : ∃ v : Fin V, slackMatrix Q i v = 0 := by
  obtain ⟨u₁, hu₁_mem, htight, _⟩ := hw
  obtain ⟨lam, hlam0, hlam1, hlamu⟩ := (Q.mem_polySet_iff_weights u₁).mp hu₁_mem
  have hsum0 : ∑ v : Fin V, lam v * slackMatrix Q i v = 0 := by
    simp_rw [slackMatrix, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam1, one_mul,
      ← dot_eq_sum_vert Q.vert u₁ lam hlamu (Q.A i), htight]
  obtain ⟨v, hv⟩ := exists_pos_of_sum_one lam hlam1
  have hterm0 : lam v * slackMatrix Q i v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
      mul_nonneg (hlam0 w) (slackMatrix_nonneg Q i w)).mp hsum0 v (Finset.mem_univ v)
  exact ⟨v, (mul_eq_zero.mp hterm0).resolve_left hv.ne'⟩

private lemma wedge_property_star {d I k V : ℕ} (P : PolytopeRep d (I + k) V)
    (hEdge : ∀ r : Fin I, HasSingleTightWitness P (finSumFinEquiv (Sum.inl r))) :
    ∀ (f : Fin k) (r : Fin I),
      ∃ v : Fin V, edgeRowsSlack P r v = 0 ∧ 0 < cubeSlack P f (P.vert v) := fun f r => by
  have hne : finSumFinEquiv (Sum.inr f) ≠ finSumFinEquiv (Sum.inl r) :=
    fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
  simpa [edgeRowsSlack, slackMatrix, cubeSlack] using
    property_star_of_single_tight P (hEdge r) (finSumFinEquiv (Sum.inr f)) hne

/-- **Theorem A1 (Single Copy):** `xc (\widehat{P}) = nonnegRank (edgeRowsSlack P) + 2k`. -/
theorem theorem_A1_cubeWedged_xc {d I k V : ℕ} (P : PolytopeRep d (I + k) V)
    (hInt : HasStrictInterior P)
    (hEdge : ∀ r : Fin I, HasSingleTightWitness P (finSumFinEquiv (Sum.inl r))) :
    xc (cubeWedgedPolytope P) = nonnegRank (edgeRowsSlack P) + 2 * k := by
  have hAllTight : ∀ i, ∃ c, slackMatrix (cubeWedgedPolytope P) i c = 0 := fun i =>
    tight_vert_of_witness _ (cubeWedgedPolytope_all_single_tight P hInt hEdge i)
  rw [yannakakis_xc_eq_nonnegRank _ (Or.inr hAllTight), cubeWedgedPolytope_slack_equiv P,
    nonnegRank_equiv_congr]
  exact rk_plus_iterWedgeMatrix_eq k (edgeRowsSlack P) (fun f v => cubeSlack P f (P.vert v))
    (edgeRowsSlack_nonneg P) (cubeSlack_vert_nonneg P) (cubeSlack_pos_of_interior P hInt)
    (wedge_property_star P hEdge)

/-- **Theorem A1 (Cartesian Square):** `xc (\widehat{P} × \widehat{P}) = nonnegRank (M_I ⊗_1 M_I) + 4k`. -/
theorem theorem_A1_cubeWedged_xc_sq {d I k V : ℕ} (P : PolytopeRep d (I + k) V)
    (hInt : HasStrictInterior P)
    (hEdge : ∀ r : Fin I, HasSingleTightWitness P (finSumFinEquiv (Sum.inl r))) :
    xc ((cubeWedgedPolytope P).prod (cubeWedgedPolytope P)) =
      nonnegRank (oneProduct (edgeRowsSlack P) (edgeRowsSlack P)) + 4 * k := by
  have : Nonempty (Fin V) := Fin.pos_iff_nonempty.mp P.nonempty_V
  have ht : ∀ r : Fin I, ∃ v : Fin V, edgeRowsSlack P r v = 0 := fun r =>
    tight_vert_of_witness P (hEdge r)
  have hAllTight : ∀ i, ∃ c, slackMatrix (cubeWedgedPolytope P) i c = 0 := fun i =>
    tight_vert_of_witness _ (cubeWedgedPolytope_all_single_tight P hInt hEdge i)
  rw [xc_prod_eq_nonnegRank_oneProduct _ _ (Or.inr hAllTight) (Or.inr hAllTight)]
  let eC := Fintype.equivFin (Fin V × (Fin k → Bool))
  have hsub : oneProduct (slackMatrix (cubeWedgedPolytope P)) (slackMatrix (cubeWedgedPolytope P)) =
      (oneProduct (iterWedgeMatrix (edgeRowsSlack P) (fun f v => cubeSlack P f (P.vert v)))
        (iterWedgeMatrix (edgeRowsSlack P) (fun f v => cubeSlack P f (P.vert v)))).submatrix
        (Equiv.sumCongr (cubeWedgeRowEquiv I k) (cubeWedgeRowEquiv I k))
        (Equiv.prodCongr eC.symm eC.symm) := by
    rw [cubeWedgedPolytope_slack_equiv P, oneProduct_submatrix]
    rfl
  rw [hsub, nonnegRank_equiv_congr]
  have hσ_pos := cubeSlack_pos_of_interior P hInt
  have hstar := wedge_property_star P hEdge
  have hrk := rk_plus_oneProduct_iterWedgeMatrix_eq (edgeRowsSlack P) (edgeRowsSlack P)
    (fun f v => cubeSlack P f (P.vert v)) (fun f v => cubeSlack P f (P.vert v))
    (edgeRowsSlack_nonneg P) (edgeRowsSlack_nonneg P)
    (cubeSlack_vert_nonneg P) (cubeSlack_vert_nonneg P)
    hσ_pos hσ_pos ht ht hstar hstar
  omega

/-- Specialization of `cubeWedgedPolytope` to `BipartiteBinarySpec.fullDimRep`. -/
noncomputable def BipartiteBinarySpec.cubeWedgedFull (S : BipartiteBinarySpec)
    (hne : S.binVerts.Nonempty) :=
  cubeWedgedPolytope (S.fullDimRep hne)

lemma BipartiteBinarySpec.cubeWedgedFull_verts_01 (S : BipartiteBinarySpec)
    (hne : S.binVerts.Nonempty) :
    ∀ c j, ((S.cubeWedgedFull hne).vert c j = 0 ∨ (S.cubeWedgedFull hne).vert c j = 1) :=
  cubeWedgedPolytope_verts_01 (S.fullDimRep hne) (S.fullDimRep_verts_01 hne) (fun f v => by
    have h01 := S.fullDimRep_cubeSlack_01 hne v f
    simpa [cubeSlack, slackMatrix] using h01)

end CubeWedgeTransferSection

end Phase6Mathlib.ZeroOneXC

