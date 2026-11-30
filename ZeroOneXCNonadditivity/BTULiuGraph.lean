import ZeroOneXCNonadditivity.TUZeroOneTransfer

/-!
# Phase 6 Sprint 10 (Module 4): Liu's `12`-Node Bipartite Graph, `Prop 10`/`Lemma 7`, & All-`L ≥ 2` Facets

## [PRIMARY_SOURCE_ANCHOR]
- **`arXiv:2611.33631v2` (Minhao Liu, 2026-11-27, §3–§4, Lemma 7, Prop 10):**
  12-node 24-edge bipartite graph `G`, matrices `R`, `X_t`, `A_s`, `b_t`, `kappa`, `39`-column
  family `S(L)`, `14`/`27`-generator cone decompositions (Prop 10 + Lemma 7).
- **Theorem A2 Infrastructure (`Phase6Mathlib.ZeroOneXC`):**
  1. Finite graph `G` verified over `ℤ` via `decide` and lifted to `ℝ` (`liuG_edge_cover_lb`).
  2. Explicit `liuBipartiteSpec L` (`D_0 = 46L + 116`, `D_full = 46L + 104`), direct `{0,1}^{D_0}`
     extreme lifts of all `39` columns of `liuSMatrix L`, and `Prop 10` + `Lemma 7` `14`/`27` UBs.
  3. Explicit all-`L ≥ 2` strict interior witness (`y_half`) and 3-family single-tight facet
     witnesses (`y_edge`, `y_half`, `y_two`) covering all `24 + 2 D_0` rows of `fullDimRep`.
-/

namespace Phase6Mathlib.ZeroOneXC

open Finset Matrix

/-! ## Section 1: Liu's 12-Node 24-Edge Bipartite Graph `G` over `ℤ` (`decide`) -/

section LiuGraphSection

/-- Fixed potential reference vertex `v_0 = 10`. -/
def liuV0 : Fin 12 := ⟨10, by norm_num⟩

/-- Bijection from `11` free nodes to `Fin 12 \ {10}`. -/
def freeToNode (u : Fin 11) : Fin 12 :=
  if h : u.val < 10 then ⟨u.val, by omega⟩ else ⟨11, by omega⟩

/-- Cluster parity indicator: odd nodes belong to clusters `{1, 3, 5}`. -/
def liuIsOdd (w : Fin 12) : Bool := (w.val / 2) % 2 == 1

/-- Even endpoint of edge `e : Fin 24` (`ei = 4*j + 2*a + b`). -/
def liuEdgeEven (e : Fin 24) : Fin 12 :=
  let j := e.val / 4
  let a := (e.val / 2) % 2
  let b := e.val % 2
  if j % 2 = 0 then ⟨2 * j + a, by omega⟩ else ⟨2 * ((j + 1) % 6) + b, by omega⟩

/-- Odd endpoint of edge `e : Fin 24`. -/
def liuEdgeOdd (e : Fin 24) : Fin 12 :=
  let j := e.val / 4
  let a := (e.val / 2) % 2
  let b := e.val % 2
  if j % 2 = 0 then ⟨2 * ((j + 1) % 6) + b, by omega⟩ else ⟨2 * j + a, by omega⟩

/-- Edge cluster type `j ∈ Fin 6` of edge `e : Fin 24`. -/
def liuEdgeType (e : Fin 24) : Fin 6 := ⟨e.val / 4, by omega⟩

/-- RHS offset `γ_e ∈ {0, 1}` (`γ = 1` iff `j ∈ {2, 3, 4}`). -/
def liuEdgeGamma (e : Fin 24) : ℤ :=
  let j := e.val / 4
  if j = 2 ∨ j = 3 ∨ j = 4 then 1 else 0

/-- Even endpoint of opposite pair `p : Fin 12` (`(C_{2s}, C_{(2s+3)%6})`). -/
def liuOppEven (p : Fin 12) : Fin 12 :=
  ⟨4 * (p.val / 4) + (p.val / 2) % 2, by omega⟩

/-- Odd endpoint of opposite pair `p : Fin 12`. -/
def liuOppOdd (p : Fin 12) : Fin 12 :=
  ⟨2 * ((2 * (p.val / 4) + 3) % 6) + p.val % 2, by omega⟩

/-- Incidence matrix `R ∈ {0, 1}^{24 × 12}` over `ℤ`. -/
def liuR_int (e : Fin 24) (v : Fin 12) : ℤ :=
  if liuEdgeEven e = v ∨ liuEdgeOdd e = v then 1 else 0

/-- Target vectors `X_t ∈ {0, 1}^{24}` (`t ∈ Fin 3`) over `ℤ`. -/
def liuX_int (t : Fin 3) (e : Fin 24) : ℤ :=
  let et := (liuEdgeType e).val
  if et = (2 * t.val + 2) % 6 ∨ et = (2 * t.val + 3) % 6 ∨ et = (2 * t.val + 4) % 6 then 1 else 0

/-- Generator vectors `A_s ∈ {0, 1}^{24}` (`s ∈ Fin 3`) over `ℤ`. -/
def liuA_int (s : Fin 3) (e : Fin 24) : ℤ :=
  if (liuEdgeType e).val = 2 * s.val then 1 else 0

/-- Affine potential shift `b_t ∈ {-1, 0, 1}^{12}` (`t ∈ Fin 3`) over `ℤ`. -/
def liuB_int (t : Fin 3) (v : Fin 12) : ℤ :=
  let c := v.val / 2
  match t with
  | 0 => 0
  | 1 => if c = 0 then 1 else if c = 3 then -1 else 0
  | 2 => if c = 1 then 1 else if c = 4 then -1 else 0

/-- Null-vector `κ ∈ {-1, 1}^{12}` satisfying `R κ = 0`. -/
def liuKappa_int (v : Fin 12) : ℤ :=
  if (v.val / 2) % 2 = 0 then 1 else -1

/-- Kill-type selector choosing `t` such that `X_t e = 0`. -/
def liuKillType (e : Fin 24) : Fin 3 :=
  ⟨(liuEdgeType e).val / 2, by have := (liuEdgeType e).isLt; omega⟩

/-- Edge at position `j` of the `6`-cycle determined by choice vector `c : Fin 6 → Bool`. -/
def liuCycEdge (c : Fin 6 → Bool) (j : Fin 6) : Fin 24 :=
  let a := if c j then 1 else 0
  let b := if c ⟨(j.val + 1) % 6, by omega⟩ then 1 else 0
  ⟨4 * j.val + 2 * a + b, by
    have := j.isLt
    have ha : (if c j then 1 else 0) ≤ 1 := by split_ifs <;> norm_num
    have hb : (if c ⟨(j.val + 1) % 6, by omega⟩ then 1 else 0) ≤ 1 := by split_ifs <;> norm_num
    omega⟩

/-- Alternating cycle sign `(+1 for j even, -1 for j odd)`. -/
def liuCycSign (j : Fin 6) : ℤ := if j.val % 2 = 0 then 1 else -1

lemma liu_freeToNode_ne_v0 : ∀ u : Fin 11, freeToNode u ≠ liuV0 := by decide

lemma liu_freeToNode_inj : ∀ u₁ u₂ : Fin 11, freeToNode u₁ = freeToNode u₂ → u₁ = u₂ := by decide

lemma liu_freeToNode_surj : ∀ w : Fin 12, w ≠ liuV0 → ∃ u : Fin 11, freeToNode u = w := by decide

lemma liu_edge_parity :
    ∀ e : Fin 24, liuIsOdd (liuEdgeEven e) = false ∧ liuIsOdd (liuEdgeOdd e) = true := by decide

lemma liu_opp_parity :
    ∀ p : Fin 12, liuIsOdd (liuOppEven p) = false ∧ liuIsOdd (liuOppOdd p) = true := by decide

lemma liu_edge_simple :
    ∀ u v : Fin 12, u ≠ v →
      (Finset.univ.filter fun e : Fin 24 => liuR_int e u = 1 ∧ liuR_int e v = 1).card ≤ 1 := by
  decide

lemma liu_deg_four :
    ∀ v : Fin 12, (Finset.univ.filter fun e : Fin 24 => liuR_int e v = 1).card = 4 := by decide

lemma liu_R_kappa_zero :
    ∀ e : Fin 24, (∑ v : Fin 12, liuR_int e v * liuKappa_int v) = 0 := by decide

lemma liu_X_affine_eq :
    ∀ t : Fin 3, ∀ e : Fin 24,
      liuX_int t e = liuX_int 0 e + ∑ v : Fin 12, liuR_int e v * liuB_int t v := by decide

lemma liu_X_total_weight_12 :
    ∀ t : Fin 3, (∑ e : Fin 24, liuX_int t e) = 12 := by decide

lemma liu_X_killType_zero :
    ∀ e : Fin 24, liuX_int (liuKillType e) e = 0 := by decide

lemma liu_cyc_sum_R_zero :
    ∀ (c : Fin 6 → Bool) (v : Fin 12),
      (∑ j : Fin 6, liuCycSign j * liuR_int (liuCycEdge c j) v) = 0 := by decide

lemma liu_cyc_sum_X_one :
    ∀ (c : Fin 6 → Bool) (t : Fin 3),
      (∑ j : Fin 6, liuCycSign j * liuX_int t (liuCycEdge c j)) = 1 := by decide

lemma liu_cyc_inc_at_node :
    ∀ (c : Fin 6 → Bool) (v : Fin 12),
      (Finset.univ.filter fun j : Fin 6 => j.val % 2 = 0 ∧ liuR_int (liuCycEdge c j) v = 1).card ≤ 1 ∧
      (Finset.univ.filter fun j : Fin 6 => j.val % 2 ≠ 0 ∧ liuR_int (liuCycEdge c j) v = 1).card ≤ 1 := by
  decide

/-- Explicit `6`-cycle avoiding both endpoints of a chosen edge `e` (hence avoiding any subset of `{e_even, e_odd}`). -/
def liuCycAvoidEdge (e : Fin 24) : Fin 6 → Bool := fun j =>
  let u0 : Fin 12 := ⟨2 * j.val, by omega⟩
  u0 = liuEdgeEven e ∨ u0 = liuEdgeOdd e

lemma liu_cyc_avoids_edge :
    ∀ e : Fin 24, ∀ j : Fin 6,
      liuR_int (liuCycEdge (liuCycAvoidEdge e) j) (liuEdgeEven e) = 0 ∧
      liuR_int (liuCycEdge (liuCycAvoidEdge e) j) (liuEdgeOdd e) = 0 := by decide

lemma liu_cyc_avoids_node :
    ∀ v : Fin 12, ∃ c : Fin 6 → Bool, ∀ j : Fin 6, liuR_int (liuCycEdge c j) v = 0 := fun v =>
  ⟨fun j => decide ((⟨2 * j.val, by omega⟩ : Fin 12) = v), by
    revert v; decide⟩

lemma liu_lemma7_14_eq :
    ∀ t : Fin 3, ∀ e : Fin 24,
      liuX_int t e = match t with
        | 0 => liuA_int 1 e + liuR_int e 8 + liuR_int e 9
        | 1 => liuA_int 0 e + liuR_int e 10 + liuR_int e 11
        | 2 => liuA_int 0 e + liuR_int e 4 + liuR_int e 5 := by decide

/-- Common index `s ∉ {t₁, t₂}` in `Fin 3` for Lemma 7 (27 generators). -/
def liuCommonS (t₁ t₂ : Fin 3) : Fin 3 :=
  if t₁ ≠ 0 ∧ t₂ ≠ 0 then 0 else if t₁ ≠ 1 ∧ t₂ ≠ 1 then 1 else 2

/-- Vertex indicator coefficient of `(t, s)` star cluster at vertex `v` (`0` or `1`). -/
def liuStarCoeff (t s : Fin 3) (v : Fin 12) : ℤ :=
  match t.val, s.val with
  | 0, 1 => if v = 8 ∨ v = 9 then 1 else 0
  | 0, 2 => if v = 6 ∨ v = 7 then 1 else 0
  | 1, 2 => if v = 0 ∨ v = 1 then 1 else 0
  | 1, 0 => if v = 10 ∨ v = 11 then 1 else 0
  | 2, 0 => if v = 4 ∨ v = 5 then 1 else 0
  | 2, 1 => if v = 2 ∨ v = 3 then 1 else 0
  | _, _ => 0

lemma liu_commonS_ne : ∀ t₁ t₂ : Fin 3, liuCommonS t₁ t₂ ≠ t₁ ∧ liuCommonS t₁ t₂ ≠ t₂ := by decide

lemma liu_lemma7_27_eq :
    ∀ t s : Fin 3, t ≠ s → ∀ e : Fin 24,
      liuX_int t e = liuA_int s e + ∑ v : Fin 12, liuStarCoeff t s v * liuR_int e v := by decide

lemma liu_starCoeff_nonneg : ∀ t s : Fin 3, ∀ v : Fin 12, 0 ≤ liuStarCoeff t s v := by decide

lemma liu_edge_endpoints_in_R :
    ∀ e : Fin 24, ∀ v : Fin 12, liuR_int e v = 1 ↔ (liuEdgeEven e = v ∨ liuEdgeOdd e = v) := by
  decide

lemma liu_R_int_01 : ∀ e : Fin 24, ∀ v : Fin 12, liuR_int e v = 0 ∨ liuR_int e v = 1 := by decide

lemma liu_X_int_01 : ∀ t : Fin 3, ∀ e : Fin 24, liuX_int t e = 0 ∨ liuX_int t e = 1 := by decide

lemma liu_A_int_01 : ∀ s : Fin 3, ∀ e : Fin 24, liuA_int s e = 0 ∨ liuA_int s e = 1 := by decide

lemma liu_edge_card_two_endpoints :
    ∀ e : Fin 24, (Finset.univ.filter fun v : Fin 12 => liuR_int e v = 1).card = 2 := by decide

/-- Graph `G` edge-cover lower bound: `|E(T)| ≥ |T| + 3` for every nonempty `T ⊆ V(G)`. -/
theorem liuG_edge_cover_lb (T : Finset (Fin 12)) (hT : T.Nonempty) :
    T.card + 3 ≤ (Finset.univ.filter fun e : Fin 24 =>
      liuEdgeEven e ∈ T ∨ liuEdgeOdd e ∈ T).card := by
  let E := Finset.univ.filter fun e : Fin 24 => liuEdgeEven e ∈ T ∨ liuEdgeOdd e ∈ T
  change T.card + 3 ≤ E.card
  by_cases h1 : T.card = 1
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
    have hEq : E = Finset.univ.filter fun e : Fin 24 => liuR_int e v = 1 := by
      ext e
      simp only [E, hv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        liu_edge_endpoints_in_R]
    rw [hEq, liu_deg_four v, h1]
  · by_cases h2 : T.card = 2
    · obtain ⟨u, v, huv, hv⟩ := Finset.card_eq_two.mp h2
      let Eu := Finset.univ.filter fun e : Fin 24 => liuR_int e u = 1
      let Ev := Finset.univ.filter fun e : Fin 24 => liuR_int e v = 1
      have hEq : E = Eu ∪ Ev := by
        ext e; simp only [E, Eu, Ev, hv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton, liu_edge_endpoints_in_R]
        tauto
      have hInt_eq : Eu ∩ Ev =
          Finset.univ.filter fun e : Fin 24 => liuR_int e u = 1 ∧ liuR_int e v = 1 := by
        ext e; simp [Eu, Ev]
      have hInt_le : (Eu ∩ Ev).card ≤ 1 := hInt_eq ▸ liu_edge_simple u v huv
      have hu4 : Eu.card = 4 := liu_deg_four u
      have hv4 : Ev.card = 4 := liu_deg_four v
      have hun := Finset.card_union_add_card_inter Eu Ev
      rw [hEq, h2]
      omega
    · have h3 : 3 ≤ T.card := by have := hT.card_pos; omega
      have hlhs : (∑ v ∈ T, (Finset.univ.filter fun e : Fin 24 => liuR_int e v = 1).card) =
          4 * T.card := by
        simp_rw [liu_deg_four, Finset.sum_const, smul_eq_mul]; ring
      have hswap : (∑ v ∈ T, (Finset.univ.filter fun e : Fin 24 => liuR_int e v = 1).card) =
          ∑ e : Fin 24, (T.filter fun v => liuR_int e v = 1).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
      have hrhs : (∑ e : Fin 24, (T.filter fun v => liuR_int e v = 1).card) ≤ 2 * E.card := by
        calc (∑ e : Fin 24, (T.filter fun v => liuR_int e v = 1).card)
            = ∑ e ∈ E, (T.filter fun v => liuR_int e v = 1).card := by
              rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
                (p := fun e => liuEdgeEven e ∈ T ∨ liuEdgeOdd e ∈ T)]
              have hzero : (∑ e ∈ Finset.univ.filter (fun e : Fin 24 => ¬(liuEdgeEven e ∈ T ∨ liuEdgeOdd e ∈ T)),
                  (T.filter fun v => liuR_int e v = 1).card) = 0 := by
                refine Finset.sum_eq_zero fun e he => ?_
                have hno := (Finset.mem_filter.mp he).2
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro v hv hr
                rw [liu_edge_endpoints_in_R] at hr
                exact hno (hr.elim (fun h => Or.inl (h ▸ hv)) (fun h => Or.inr (h ▸ hv)))
              rw [hzero, add_zero]
          _ ≤ ∑ _e ∈ E, 2 := by
              refine Finset.sum_le_sum fun e _ => ?_
              exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))).trans
                (liu_edge_card_two_endpoints e).le
          _ = 2 * E.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
      omega

/-- Real incidence matrix `R`. -/
def liuR (e : Fin 24) (v : Fin 12) : ℝ := (liuR_int e v : ℝ)
/-- Real target vectors `X_t`. -/
def liuX (t : Fin 3) (e : Fin 24) : ℝ := (liuX_int t e : ℝ)
/-- Real cone generators `A_s`. -/
def liuA (s : Fin 3) (e : Fin 24) : ℝ := (liuA_int s e : ℝ)
/-- Real potential shift `b_t`. -/
def liuB (t : Fin 3) (v : Fin 12) : ℝ := (liuB_int t v : ℝ)
/-- Real null vector `κ`. -/
def liuKappa (v : Fin 12) : ℝ := (liuKappa_int v : ℝ)

lemma liuR_nonneg (e : Fin 24) (v : Fin 12) : 0 ≤ liuR e v := by
  dsimp only [liuR]; rcases liu_R_int_01 e v with h | h <;> simp [h]

lemma liuX_nonneg (t : Fin 3) (e : Fin 24) : 0 ≤ liuX t e := by
  dsimp only [liuX]; rcases liu_X_int_01 t e with h | h <;> simp [h]

lemma liuA_nonneg (s : Fin 3) (e : Fin 24) : 0 ≤ liuA s e := by
  dsimp only [liuA]; rcases liu_A_int_01 s e with h | h <;> simp [h]

end LiuGraphSection

/-! ## Section 2: `liuBipartiteSpec`, `39`-Col Binary Lifts, `Prop 10` & `Lemma 7` `14`/`27` UBs -/

section LiuSpecAndProp10Section

/-- Inverse of `freeToNode` on `V(G) \ {10}` (`total` default when `w = 10`). -/
def nodeToFree (w : Fin 12) : Fin 11 :=
  if h : w.val < 10 then ⟨w.val, by omega⟩ else ⟨10, by norm_num⟩

lemma liu_freeToNode_nodeToFree : ∀ w : Fin 12, w ≠ liuV0 → freeToNode (nodeToFree w) = w := by
  decide

lemma liu_nodeToFree_freeToNode : ∀ u : Fin 11, nodeToFree (freeToNode u) = u := by decide

lemma liu_even_edges_ne_v0 : ∀ e : Fin 24, liuEdgeEven e ≠ liuV0 := by decide

lemma liu_opp_even_ne_v0 : ∀ p : Fin 12, liuOppEven p ≠ liuV0 := by decide

lemma liu_even_odd_isOdd :
    ∀ e : Fin 24, liuIsOdd (freeToNode (nodeToFree (liuEdgeEven e))) = false ∧
      (∀ u, (if liuEdgeOdd e = liuV0 then none else some (nodeToFree (liuEdgeOdd e))) = some u →
        liuIsOdd (freeToNode u) = true) := by decide

lemma liu_opp_even_odd_isOdd :
    ∀ p : Fin 12, liuIsOdd (freeToNode (nodeToFree (liuOppEven p))) = false ∧
      (∀ u, (if liuOppOdd p = liuV0 then none else some (nodeToFree (liuOppOdd p))) = some u →
        liuIsOdd (freeToNode u) = true) := by decide

/-- Bipartite binary spec for `Q_{01}(L)` (`D_0 = 46L + 116`, `D_full = 46L + 104`). -/
@[reducible] def liuBipartiteSpec (L : ℕ) : BipartiteBinarySpec where
  nU := 11
  rC := 12
  I := 24
  Kz := 2 * L + 4
  KwRem := 2 * L + 5
  isOdd u := liuIsOdd (freeToNode u)
  eqEven p := nodeToFree (liuOppEven p)
  hEqEven p := (liu_opp_even_odd_isOdd p).1
  eqOdd p := if liuOppOdd p = liuV0 then none else some (nodeToFree (liuOppOdd p))
  hEqOdd p u h := (liu_opp_even_odd_isOdd p).2 u h
  rhsEq p := (L : ℤ) + 2 + (if liuOppOdd p = liuV0 then 0 else (L : ℤ) + 2)
  ubEven e := nodeToFree (liuEdgeEven e)
  hUbEven e := (liu_even_odd_isOdd e).1
  ubOdd e := if liuEdgeOdd e = liuV0 then none else some (nodeToFree (liuEdgeOdd e))
  hUbOdd e u h := (liu_even_odd_isOdd e).2 u h
  rhsUb e := ((L : ℤ) + 2) + (if liuEdgeOdd e = liuV0 then 0 else (L : ℤ) + 2) - liuEdgeGamma e

noncomputable instance instFintypeLiuBinCode (L : ℕ) :
    Fintype (liuBipartiteSpec L).BinCode :=
  BipartiteBinarySpec.instFintypeBinCode (liuBipartiteSpec L)

lemma liuSpec_D0 (L : ℕ) : (liuBipartiteSpec L).D0 = 46 * L + 116 := by
  dsimp [BipartiteBinarySpec.D0, liuBipartiteSpec]; ring

lemma liuSpec_Dfull (L : ℕ) : (liuBipartiteSpec L).Dfull = 46 * L + 104 := by
  dsimp [BipartiteBinarySpec.Dfull, liuBipartiteSpec]; ring

/-- Unary `0/1` prefix vector of length `K` with `c` ones (`c ≤ K`). -/
def unaryBinVec (K c : ℕ) : Fin K → ℝ := fun s => if s.val < c then 1 else 0

lemma unaryBinVec_01 (K c : ℕ) (s : Fin K) : unaryBinVec K c s = 0 ∨ unaryBinVec K c s = 1 := by
  dsimp only [unaryBinVec]; split_ifs <;> simp

lemma sum_unaryBinVec : ∀ (K c : ℕ), c ≤ K → (∑ s : Fin K, unaryBinVec K c s) = (c : ℝ) := by
  intro K c hc
  calc (∑ s : Fin K, unaryBinVec K c s)
      = ∑ s : Fin K, if s.val < c then (1 : ℝ) else 0 := rfl
    _ = ((Finset.univ.filter fun s : Fin K => s.val < c).card : ℝ) := by
        simp [Finset.sum_boole]
    _ = (c : ℝ) := by
        congr 1
        have hbij : (Finset.univ.filter fun s : Fin K => s.val < c) =
            Finset.image (fun j : Fin c => ⟨j.val, by have := j.isLt; omega⟩) Finset.univ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h; exact ⟨⟨s.val, h⟩, Fin.ext rfl⟩
          · rintro ⟨j, hj⟩; subst hj; exact j.isLt
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
          Finset.card_univ, Fintype.card_fin]

/-- Assemble `Fin (liuBipartiteSpec L).D0 → ℝ` from `11` node-blocks and `12` opp-blocks. -/
def mkLiuVec (L : ℕ) (zBlk : Fin 11 → Fin (2 * L + 4) → ℝ)
    (wBlk : Fin 12 → Fin (2 * L + 6) → ℝ) : Fin (liuBipartiteSpec L).D0 → ℝ := fun r =>
  (finSumFinEquiv.symm r).elim
    (fun a => let q := finProdFinEquiv.symm a; zBlk q.1 q.2)
    (fun b => let q := finProdFinEquiv.symm b; wBlk q.1 q.2)

lemma mkLiuVec_zSum (L : ℕ) (zBlk : Fin 11 → Fin (2 * L + 4) → ℝ)
    (wBlk : Fin 12 → Fin (2 * L + 6) → ℝ) (u : Fin 11) :
    (liuBipartiteSpec L).zSum (mkLiuVec L zBlk wBlk) u = ∑ s : Fin (2 * L + 4), zBlk u s := by
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only [mkLiuVec, BipartiteBinarySpec.zIdx, liuBipartiteSpec]
  rw [Equiv.symm_apply_apply, Sum.elim_inl, Equiv.symm_apply_apply]

lemma mkLiuVec_wSum (L : ℕ) (zBlk : Fin 11 → Fin (2 * L + 4) → ℝ)
    (wBlk : Fin 12 → Fin (2 * L + 6) → ℝ) (p : Fin 12) :
    (liuBipartiteSpec L).wSum (mkLiuVec L zBlk wBlk) p = ∑ s : Fin (2 * L + 6), wBlk p s := by
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only [mkLiuVec, BipartiteBinarySpec.wIdx, liuBipartiteSpec]
  rw [Equiv.symm_apply_apply, Sum.elim_inr, Equiv.symm_apply_apply]

/-- Node potential helper mapping `11` `z`-block sums (with `y_{10} = 0`) to `Fin 12 → ℝ`. -/
def yOfBlockSums (L : ℕ) (zSums : Fin 11 → ℝ) (w : Fin 12) : ℝ :=
  if w = liuV0 then 0 else zSums (nodeToFree w) - ((L : ℝ) + 2)

lemma mkLiuVec_mem_polySet01_iff (L : ℕ) (zBlk : Fin 11 → Fin (2 * L + 4) → ℝ)
    (wBlk : Fin 12 → Fin (2 * L + 6) → ℝ)
    (hz01 : ∀ u s, 0 ≤ zBlk u s ∧ zBlk u s ≤ 1)
    (hw01 : ∀ p s, 0 ≤ wBlk p s ∧ wBlk p s ≤ 1) :
    mkLiuVec L zBlk wBlk ∈ (liuBipartiteSpec L).polySet01 ↔
      (∀ p : Fin 12,
        yOfBlockSums L (fun u => ∑ s, zBlk u s) (liuOppEven p) +
          yOfBlockSums L (fun u => ∑ s, zBlk u s) (liuOppOdd p) = ∑ s, wBlk p s) ∧
      (∀ e : Fin 24,
        0 ≤ yOfBlockSums L (fun u => ∑ s, zBlk u s) (liuEdgeEven e) +
          yOfBlockSums L (fun u => ∑ s, zBlk u s) (liuEdgeOdd e) + (liuEdgeGamma e : ℝ)) := by
  let y := yOfBlockSums L (fun u => ∑ s, zBlk u s)
  have hy_even : ∀ w : Fin 12, w ≠ liuV0 →
      (∑ s, zBlk (nodeToFree w) s) = y w + ((L : ℝ) + 2) := fun w hw => by
    simp [y, yOfBlockSums, hw]
  have hy_odd_eq : ∀ p : Fin 12, (liuBipartiteSpec L).optZSum (mkLiuVec L zBlk wBlk)
      ((liuBipartiteSpec L).eqOdd p) =
      y (liuOppOdd p) + (if liuOppOdd p = liuV0 then 0 else (L : ℝ) + 2) := fun p => by
    dsimp only [liuBipartiteSpec]
    by_cases h10 : liuOppOdd p = liuV0
    · simp [BipartiteBinarySpec.optZSum, h10, y, yOfBlockSums]
    · simp only [BipartiteBinarySpec.optZSum, h10, ite_false]
      rw [mkLiuVec_zSum]; exact hy_even _ h10
  have hy_odd_ub : ∀ e : Fin 24, (liuBipartiteSpec L).optZSum (mkLiuVec L zBlk wBlk)
      ((liuBipartiteSpec L).ubOdd e) =
      y (liuEdgeOdd e) + (if liuEdgeOdd e = liuV0 then 0 else (L : ℝ) + 2) := fun e => by
    dsimp only [liuBipartiteSpec]
    by_cases h10 : liuEdgeOdd e = liuV0
    · simp [BipartiteBinarySpec.optZSum, h10, y, yOfBlockSums]
    · simp only [BipartiteBinarySpec.optZSum, h10, ite_false]
      rw [mkLiuVec_zSum]; exact hy_even _ h10
  have hbox : ∀ r, 0 ≤ mkLiuVec L zBlk wBlk r ∧ mkLiuVec L zBlk wBlk r ≤ 1 := fun r => by
    dsimp only [mkLiuVec]
    cases finSumFinEquiv.symm r with
    | inl a => exact hz01 _ _
    | inr b => exact hw01 _ _
  rw [BipartiteBinarySpec.mem_polySet01_iff]
  constructor
  · rintro ⟨_, heq, hub⟩
    refine ⟨fun p => ?_, fun e => ?_⟩
    · have hp := heq p
      have hev : (liuBipartiteSpec L).zSum (mkLiuVec L zBlk wBlk) ((liuBipartiteSpec L).eqEven p) =
          y (liuOppEven p) + ((L : ℝ) + 2) := by
        dsimp only [liuBipartiteSpec]; rw [mkLiuVec_zSum, hy_even _ (liu_opp_even_ne_v0 p)]
      have hws := mkLiuVec_wSum L zBlk wBlk p
      have hro : ((liuBipartiteSpec L).rhsEq p : ℝ) = ((L : ℝ) + 2) +
          if liuOppOdd p = liuV0 then 0 else (L : ℝ) + 2 := by
        dsimp only [liuBipartiteSpec]; push_cast; split_ifs <;> simp
      rw [hev, hy_odd_eq p, hws, hro] at hp; linarith
    · have he := hub e
      have hev : (liuBipartiteSpec L).zSum (mkLiuVec L zBlk wBlk) ((liuBipartiteSpec L).ubEven e) =
          y (liuEdgeEven e) + ((L : ℝ) + 2) := by
        dsimp only [liuBipartiteSpec]; rw [mkLiuVec_zSum, hy_even _ (liu_even_edges_ne_v0 e)]
      have hru : ((liuBipartiteSpec L).rhsUb e : ℝ) = ((L : ℝ) + 2) +
          (if liuEdgeOdd e = liuV0 then 0 else (L : ℝ) + 2) - (liuEdgeGamma e : ℝ) := by
        dsimp only [liuBipartiteSpec]; push_cast; split_ifs <;> simp
      rw [hev, hy_odd_ub e, hru] at he; linarith
  · rintro ⟨heq, hub⟩
    refine ⟨hbox, fun p => ?_, fun e => ?_⟩
    · have hev : (liuBipartiteSpec L).zSum (mkLiuVec L zBlk wBlk) ((liuBipartiteSpec L).eqEven p) =
          y (liuOppEven p) + ((L : ℝ) + 2) := by
        dsimp only [liuBipartiteSpec]; rw [mkLiuVec_zSum, hy_even _ (liu_opp_even_ne_v0 p)]
      have hws := mkLiuVec_wSum L zBlk wBlk p
      have hro : ((liuBipartiteSpec L).rhsEq p : ℝ) = ((L : ℝ) + 2) +
          if liuOppOdd p = liuV0 then 0 else (L : ℝ) + 2 := by
        dsimp only [liuBipartiteSpec]; push_cast; split_ifs <;> simp
      rw [hev, hy_odd_eq p, hws, hro]; linarith [heq p]
    · have hev : (liuBipartiteSpec L).zSum (mkLiuVec L zBlk wBlk) ((liuBipartiteSpec L).ubEven e) =
          y (liuEdgeEven e) + ((L : ℝ) + 2) := by
        dsimp only [liuBipartiteSpec]; rw [mkLiuVec_zSum, hy_even _ (liu_even_edges_ne_v0 e)]
      have hru : ((liuBipartiteSpec L).rhsUb e : ℝ) = ((L : ℝ) + 2) +
          (if liuEdgeOdd e = liuV0 then 0 else (L : ℝ) + 2) - (liuEdgeGamma e : ℝ) := by
        dsimp only [liuBipartiteSpec]; push_cast; split_ifs <;> simp
      rw [hev, hy_odd_ub e, hru]; linarith [hub e]

/-- Liu's `24 × 39` matrix `S(L)` indexed by `Fin 24 × (Fin 3 × Option (Fin 12))`. -/
def liuSMatrix (L : ℕ) : Matrix (Fin 24) (Fin 3 × Option (Fin 12)) ℝ :=
  fun e q => liuX q.1 e + match q.2 with | none => 0 | some u => (L : ℝ) * liuR e u

/-- Integer column potential realizing column `(t, u_opt)` of `S(L)`. -/
def liuColDelta_int (u_opt : Option (Fin 12)) (w : Fin 12) : ℤ :=
  match u_opt with
  | none => 0
  | some u => (if w = u then 1 else 0) + (if u = liuV0 then liuKappa_int w else 0)

def liuColY_int (L : ℕ) (t : Fin 3) (u_opt : Option (Fin 12)) (w : Fin 12) : ℤ :=
  liuB_int t w + (L : ℤ) * liuColDelta_int u_opt w

lemma liuColY_v0_zero :
    ∀ (t : Fin 3) (u_opt : Option (Fin 12)),
      liuB_int t liuV0 = 0 ∧ liuColDelta_int u_opt liuV0 = 0 := by decide

lemma liuColY_bounds_int :
    ∀ (t : Fin 3) (u_opt : Option (Fin 12)) (w : Fin 12),
      -1 ≤ liuB_int t w ∧ liuB_int t w ≤ 1 ∧ -1 ≤ liuColDelta_int u_opt w ∧ liuColDelta_int u_opt w ≤ 1 := by
  decide

lemma liuColY_opp_bounds_int :
    ∀ (t : Fin 3) (u_opt : Option (Fin 12)) (p : Fin 12),
      0 ≤ liuB_int t (liuOppEven p) + liuB_int t (liuOppOdd p) ∧
      liuB_int t (liuOppEven p) + liuB_int t (liuOppOdd p) ≤ 0 ∧
      0 ≤ liuColDelta_int u_opt (liuOppEven p) + liuColDelta_int u_opt (liuOppOdd p) ∧
      liuColDelta_int u_opt (liuOppEven p) + liuColDelta_int u_opt (liuOppOdd p) ≤ 1 := by decide

lemma liuColY_edge_eval_int :
    ∀ (t : Fin 3) (u_opt : Option (Fin 12)) (e : Fin 24),
      liuB_int t (liuEdgeEven e) + liuB_int t (liuEdgeOdd e) + liuEdgeGamma e = liuX_int t e ∧
      liuColDelta_int u_opt (liuEdgeEven e) + liuColDelta_int u_opt (liuEdgeOdd e) =
        match u_opt with | none => 0 | some u => liuR_int e u := by decide

/-- Explicit `{0,1}^{D_0}` unary lift of column `(t, u_opt)` of `S(L)`. -/
def liuColLift (L : ℕ) (t : Fin 3) (u_opt : Option (Fin 12)) : Fin (liuBipartiteSpec L).D0 → ℝ :=
  mkLiuVec L
    (fun u => unaryBinVec (2 * L + 4) (Int.toNat (liuColY_int L t u_opt (freeToNode u) + (L : ℤ) + 2)))
    (fun p => unaryBinVec (2 * L + 6)
      (Int.toNat (liuColY_int L t u_opt (liuOppEven p) + liuColY_int L t u_opt (liuOppOdd p))))

lemma liuColLift_in_binVerts (L : ℕ) (t : Fin 3) (u_opt : Option (Fin 12)) :
    liuColLift L t u_opt ∈ (liuBipartiteSpec L).binVerts := by
  have hz_bound : ∀ w : Fin 12,
      (0 : ℤ) ≤ liuColY_int L t u_opt w + (L : ℤ) + 2 ∧
      liuColY_int L t u_opt w + (L : ℤ) + 2 ≤ 2 * (L : ℤ) + 4 := fun w => by
    rcases liuColY_bounds_int t u_opt w with ⟨hb1, hb2, hd1, hd2⟩
    have hL : (0 : ℤ) ≤ L := Int.natCast_nonneg L
    dsimp only [liuColY_int]; constructor <;> nlinarith
  have hw_bound : ∀ p : Fin 12,
      (0 : ℤ) ≤ liuColY_int L t u_opt (liuOppEven p) + liuColY_int L t u_opt (liuOppOdd p) ∧
      liuColY_int L t u_opt (liuOppEven p) + liuColY_int L t u_opt (liuOppOdd p) ≤ 2 * (L : ℤ) + 6 := fun p => by
    rcases liuColY_opp_bounds_int t u_opt p with ⟨hb1, hb2, hd1, hd2⟩
    have hL : (0 : ℤ) ≤ L := Int.natCast_nonneg L
    dsimp only [liuColY_int]; constructor <;> nlinarith
  have hz_le : ∀ u : Fin 11,
      Int.toNat (liuColY_int L t u_opt (freeToNode u) + (L : ℤ) + 2) ≤ 2 * L + 4 := fun u => by
    have h := (hz_bound (freeToNode u)).2; omega
  have hw_le : ∀ p : Fin 12,
      Int.toNat (liuColY_int L t u_opt (liuOppEven p) + liuColY_int L t u_opt (liuOppOdd p)) ≤ 2 * L + 6 := fun p => by
    have h := (hw_bound p).2; omega
  have hmem : liuColLift L t u_opt ∈ (liuBipartiteSpec L).polySet01 := by
    have hz01 : ∀ u s, 0 ≤ unaryBinVec (2 * L + 4) (Int.toNat (liuColY_int L t u_opt (freeToNode u) + (L : ℤ) + 2)) s ∧
        unaryBinVec (2 * L + 4) (Int.toNat (liuColY_int L t u_opt (freeToNode u) + (L : ℤ) + 2)) s ≤ 1 :=
      fun u s => by rcases unaryBinVec_01 (2 * L + 4) _ s with h | h <;> rw [h] <;> norm_num
    have hw01 : ∀ p s, 0 ≤ unaryBinVec (2 * L + 6) (Int.toNat (liuColY_int L t u_opt (liuOppEven p) + liuColY_int L t u_opt (liuOppOdd p))) s ∧
        unaryBinVec (2 * L + 6) (Int.toNat (liuColY_int L t u_opt (liuOppEven p) + liuColY_int L t u_opt (liuOppOdd p))) s ≤ 1 :=
      fun p s => by rcases unaryBinVec_01 (2 * L + 6) _ s with h | h <;> rw [h] <;> norm_num
    dsimp only [liuColLift]
    rw [mkLiuVec_mem_polySet01_iff L _ _ hz01 hw01]
    have hy_eq : ∀ w : Fin 12,
        yOfBlockSums L (fun u => ∑ s : Fin (2 * L + 4),
          unaryBinVec (2 * L + 4) (Int.toNat (liuColY_int L t u_opt (freeToNode u) + (L : ℤ) + 2)) s) w =
        (liuColY_int L t u_opt w : ℝ) := fun w => by
      dsimp only [yOfBlockSums]
      by_cases hw : w = liuV0
      · subst hw
        rcases liuColY_v0_zero t u_opt with ⟨hb0, hd0⟩
        simp [liuColY_int, hb0, hd0]
      · simp only [hw, ite_false]
        rw [sum_unaryBinVec _ _ (hz_le (nodeToFree w)), liu_freeToNode_nodeToFree w hw]
        have hz0 := (hz_bound w).1
        have heq : ((Int.toNat (liuColY_int L t u_opt w + (L : ℤ) + 2) : ℤ) : ℝ) =
            ((liuColY_int L t u_opt w + (L : ℤ) + 2 : ℤ) : ℝ) := by
          rw [Int.toNat_of_nonneg hz0]
        push_cast at heq ⊢; linarith
    refine ⟨fun p => ?_, fun e => ?_⟩
    · rw [hy_eq _, hy_eq _, sum_unaryBinVec _ _ (hw_le p)]
      have heq : ((Int.toNat (liuColY_int L t u_opt (liuOppEven p) + liuColY_int L t u_opt (liuOppOdd p)) : ℤ) : ℝ) =
          ((liuColY_int L t u_opt (liuOppEven p) + liuColY_int L t u_opt (liuOppOdd p) : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (hw_bound p).1]
      push_cast at heq ⊢; linarith
    · rw [hy_eq _, hy_eq _]
      rcases liuColY_edge_eval_int t u_opt e with ⟨hX, hR⟩
      have he_val : (0 : ℤ) ≤ liuColY_int L t u_opt (liuEdgeEven e) +
          liuColY_int L t u_opt (liuEdgeOdd e) + liuEdgeGamma e := by
        rw [show liuColY_int L t u_opt (liuEdgeEven e) + liuColY_int L t u_opt (liuEdgeOdd e) + liuEdgeGamma e =
            (liuB_int t (liuEdgeEven e) + liuB_int t (liuEdgeOdd e) + liuEdgeGamma e) +
            (L : ℤ) * (liuColDelta_int u_opt (liuEdgeEven e) + liuColDelta_int u_opt (liuEdgeOdd e)) from by
          dsimp only [liuColY_int]; ring, hX, hR]
        rcases liu_X_int_01 t e with hx | hx
        · cases u_opt with
          | none => simp [hx]
          | some u => rcases liu_R_int_01 e u with hr | hr <;> simp [hx, hr]
        · cases u_opt with
          | none => simp [hx]
          | some u => rcases liu_R_int_01 e u with hr | hr <;> [simp [hx, hr]; (simp [hx, hr]; omega)]
      exact_mod_cast he_val
  refine ⟨hmem, fun r => ?_⟩
  dsimp only [liuColLift, mkLiuVec]
  cases finSumFinEquiv.symm r <;> apply unaryBinVec_01

lemma liu_binVerts_nonempty (L : ℕ) : (liuBipartiteSpec L).binVerts.Nonempty :=
  ⟨liuColLift L 0 none, liuColLift_in_binVerts L 0 none⟩

/-- Edge-row slack matrix `M_{01}(L)` of `fullDimRep` on `liuBipartiteSpec L`. -/
noncomputable def liuEdgeSlack (L : ℕ) :
    Matrix (Fin 24) (Fin (Fintype.card (liuBipartiteSpec L).BinCode)) ℝ :=
  edgeRowsSlack ((liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L))

lemma liuEdgeSlack_nonneg (L : ℕ) (e v) : 0 ≤ liuEdgeSlack L e v :=
  edgeRowsSlack_nonneg _ e v

/-- Direct injection of all `39` columns of `liuSMatrix L` as extreme vertices of `Q_{01}(L)`. -/
lemma liu_S_submatrix_of_M01 (L : ℕ) :
    ∃ φ : Fin 3 × Option (Fin 12) → Fin (Fintype.card (liuBipartiteSpec L).BinCode),
      (∀ e q, liuEdgeSlack L e (φ q) = liuSMatrix L e q) ∧
      nonnegRank (liuSMatrix L) ≤ nonnegRank (liuEdgeSlack L) ∧
      nonnegRank (oneProduct (liuSMatrix L) (liuSMatrix L)) ≤
        nonnegRank (oneProduct (liuEdgeSlack L) (liuEdgeSlack L)) := by
  have : Nonempty (liuBipartiteSpec L).BinCode :=
    (liuBipartiteSpec L).nonempty_binCode_of_binVerts (liu_binVerts_nonempty L)
  let eV := Fintype.equivFin (liuBipartiteSpec L).BinCode
  let codeOf : Fin 3 × Option (Fin 12) → (liuBipartiteSpec L).BinCode := fun q =>
    ⟨fun r => decide (liuColLift L q.1 q.2 r = 1), by
      have heq : (fun r => if decide (liuColLift L q.1 q.2 r = 1) then (1 : ℝ) else 0) =
          liuColLift L q.1 q.2 := by
        ext r
        cases (liuColLift_in_binVerts L q.1 q.2).2 r with
        | inl h0 => simp [h0]
        | inr h1 => simp [h1]
      rw [heq]; exact (liuColLift_in_binVerts L q.1 q.2).1⟩
  let φ : Fin 3 × Option (Fin 12) → Fin (Fintype.card (liuBipartiteSpec L).BinCode) := fun q => eV (codeOf q)
  have hcol : ∀ e q, liuEdgeSlack L e (φ q) = liuSMatrix L e q := fun e q => by
    dsimp only [liuEdgeSlack, edgeRowsSlack]
    have hvert := (liuBipartiteSpec L).fullDimRep_edgeSlack_eq (liu_binVerts_nonempty L)
      (((liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L)).vert (φ q)) e
    change slackMatrix ((liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L))
      (finSumFinEquiv (Sum.inl e)) (φ q) = _ at hvert
    have hlift : (liuBipartiteSpec L).liftFull
        (((liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L)).vert (φ q)) =
        liuColLift L q.1 q.2 := by
      have hx_mem : liuColLift L q.1 q.2 ∈ (liuBipartiteSpec L).polySet01 :=
        (liuColLift_in_binVerts L q.1 q.2).1
      have hva : ((liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L)).vert (φ q) =
          (liuBipartiteSpec L).projFull (liuColLift L q.1 q.2) := by
        dsimp only [BipartiteBinarySpec.fullDimRep, φ]
        rw [Equiv.symm_apply_apply]
        congr 1; ext r
        cases (liuColLift_in_binVerts L q.1 q.2).2 r with
        | inl h0 => simp [codeOf, h0]
        | inr h1 => simp [codeOf, h1]
      rw [hva]; exact (liuBipartiteSpec L).liftFull_projFull_of_mem _ hx_mem
    rw [← (liuBipartiteSpec L).zSum_liftFull, ← (liuBipartiteSpec L).optZSum_liftFull] at hvert
    rw [hlift] at hvert
    rw [hvert]
    have hy_eq : ∀ w : Fin 12,
        yOfBlockSums L (fun u => ∑ s : Fin (2 * L + 4),
          unaryBinVec (2 * L + 4) (Int.toNat (liuColY_int L q.1 q.2 (freeToNode u) + (L : ℤ) + 2)) s) w =
        (liuColY_int L q.1 q.2 w : ℝ) := fun w => by
      have hz_le : ∀ u : Fin 11,
          Int.toNat (liuColY_int L q.1 q.2 (freeToNode u) + (L : ℤ) + 2) ≤ 2 * L + 4 := fun u => by
        rcases liuColY_bounds_int q.1 q.2 (freeToNode u) with ⟨hb1, hb2, hd1, hd2⟩
        have hL : (0 : ℤ) ≤ L := Int.natCast_nonneg L
        have hle : liuColY_int L q.1 q.2 (freeToNode u) + (L : ℤ) + 2 ≤ 2 * (L : ℤ) + 4 := by
          dsimp only [liuColY_int]; nlinarith
        omega
      have hz0 : (0 : ℤ) ≤ liuColY_int L q.1 q.2 w + (L : ℤ) + 2 := by
        rcases liuColY_bounds_int q.1 q.2 w with ⟨hb1, _, hd1, _⟩
        have hL : (0 : ℤ) ≤ L := Int.natCast_nonneg L
        dsimp only [liuColY_int]; nlinarith
      dsimp only [yOfBlockSums]
      by_cases hw : w = liuV0
      · subst hw; rcases liuColY_v0_zero q.1 q.2 with ⟨hb0, hd0⟩; simp [liuColY_int, hb0, hd0]
      · simp only [hw, ite_false]
        rw [sum_unaryBinVec _ _ (hz_le (nodeToFree w)), liu_freeToNode_nodeToFree w hw]
        have heq : ((Int.toNat (liuColY_int L q.1 q.2 w + (L : ℤ) + 2) : ℤ) : ℝ) =
            ((liuColY_int L q.1 q.2 w + (L : ℤ) + 2 : ℤ) : ℝ) := by
          rw [Int.toNat_of_nonneg hz0]
        push_cast at heq ⊢; linarith
    have hzs : ∀ u : Fin 11, (liuBipartiteSpec L).zSum (liuColLift L q.1 q.2) u =
        yOfBlockSums L (fun u' => ∑ s, unaryBinVec (2 * L + 4)
          (Int.toNat (liuColY_int L q.1 q.2 (freeToNode u') + (L : ℤ) + 2)) s) (freeToNode u) +
          ((L : ℝ) + 2) := fun u => by
      dsimp only [liuColLift]; rw [mkLiuVec_zSum]
      simp [yOfBlockSums, liu_freeToNode_ne_v0 u, liu_nodeToFree_freeToNode u]
    have hev : (liuBipartiteSpec L).zSum (liuColLift L q.1 q.2) ((liuBipartiteSpec L).ubEven e) =
        (liuColY_int L q.1 q.2 (liuEdgeEven e) : ℝ) + ((L : ℝ) + 2) := by
      dsimp only [liuBipartiteSpec]; rw [hzs, liu_freeToNode_nodeToFree _ (liu_even_edges_ne_v0 e), hy_eq]
    have hod : (liuBipartiteSpec L).optZSum (liuColLift L q.1 q.2) ((liuBipartiteSpec L).ubOdd e) =
        (liuColY_int L q.1 q.2 (liuEdgeOdd e) : ℝ) +
          (if liuEdgeOdd e = liuV0 then 0 else (L : ℝ) + 2) := by
      dsimp only [liuBipartiteSpec]
      by_cases h10 : liuEdgeOdd e = liuV0
      · simp [BipartiteBinarySpec.optZSum, h10, liuColY_v0_zero q.1 q.2, liuColY_int]
      · simp only [BipartiteBinarySpec.optZSum, h10, ite_false]
        rw [hzs, liu_freeToNode_nodeToFree _ h10, hy_eq]
    have hru : ((liuBipartiteSpec L).rhsUb e : ℝ) = ((L : ℝ) + 2) +
        (if liuEdgeOdd e = liuV0 then 0 else (L : ℝ) + 2) - (liuEdgeGamma e : ℝ) := by
      dsimp only [liuBipartiteSpec]; push_cast; split_ifs <;> simp
    rw [hev, hod, hru]
    rcases liuColY_edge_eval_int q.1 q.2 e with ⟨hX, hR⟩
    have heq_int : liuColY_int L q.1 q.2 (liuEdgeEven e) + liuColY_int L q.1 q.2 (liuEdgeOdd e) +
        liuEdgeGamma e = liuX_int q.1 e + (L : ℤ) * (match q.2 with | none => 0 | some u => liuR_int e u) := by
      dsimp only [liuColY_int]; rw [← hX, ← hR]; ring
    have heq_r : ((liuColY_int L q.1 q.2 (liuEdgeEven e) + liuColY_int L q.1 q.2 (liuEdgeOdd e) +
        liuEdgeGamma e : ℤ) : ℝ) =
        ((liuX_int q.1 e + (L : ℤ) * (match q.2 with | none => 0 | some u => liuR_int e u) : ℤ) : ℝ) := by
      rw [heq_int]
    dsimp only [liuSMatrix, liuX, liuR]
    cases hq2 : q.2 with
    | none => simp only [hq2] at heq_r ⊢; push_cast at heq_r; linarith
    | some u => simp only [hq2] at heq_r ⊢; push_cast at heq_r; linarith
  have hsub1 : liuSMatrix L = (liuEdgeSlack L).submatrix id φ := by
    ext e q; simp [hcol e q]
  have hsub2 : oneProduct (liuSMatrix L) (liuSMatrix L) =
      (oneProduct (liuEdgeSlack L) (liuEdgeSlack L)).submatrix id (Prod.map φ φ) := by
    ext r ⟨q₁, q₂⟩
    dsimp only [Matrix.submatrix, oneProduct, id_eq, Prod.map_apply]
    rcases r with e₁ | e₂ <;> simp [hcol]
  refine ⟨φ, hcol, ?_, ?_⟩
  · rw [hsub1]; exact nonnegRank_mono_col_submatrix (liuEdgeSlack L) (liuEdgeSlack_nonneg L) φ
  · rw [hsub2]
    exact nonnegRank_mono_col_submatrix (oneProduct (liuEdgeSlack L) (liuEdgeSlack L))
      (oneProduct_nonneg (liuEdgeSlack_nonneg L) (liuEdgeSlack_nonneg L)) (Prod.map φ φ)

private lemma liu_opp_of_cluster (s : Fin 3) (a b : Fin 2) :
    liuOppEven ⟨4 * s.val + 2 * a.val + b.val, by have := s.isLt; have := a.isLt; have := b.isLt; omega⟩ =
      ⟨2 * (2 * s.val) + a.val, by have := s.isLt; have := a.isLt; omega⟩ ∧
    liuOppOdd ⟨4 * s.val + 2 * a.val + b.val, by have := s.isLt; have := a.isLt; have := b.isLt; omega⟩ =
      ⟨2 * ((2 * s.val + 3) % 6) + b.val, by have := a.isLt; have := b.isLt; omega⟩ := by
  fin_cases s <;> fin_cases a <;> fin_cases b <;> decide

private lemma liu_edge_of_cluster (j : Fin 6) (a b : Fin 2) :
    ((liuEdgeEven ⟨4 * j.val + 2 * a.val + b.val, by have := j.isLt; have := a.isLt; have := b.isLt; omega⟩ =
        ⟨2 * j.val + a.val, by have := j.isLt; have := a.isLt; omega⟩ ∧
      liuEdgeOdd ⟨4 * j.val + 2 * a.val + b.val, by have := j.isLt; have := a.isLt; have := b.isLt; omega⟩ =
        ⟨2 * ((j.val + 1) % 6) + b.val, by have := a.isLt; have := b.isLt; omega⟩) ∨
     (liuEdgeEven ⟨4 * j.val + 2 * a.val + b.val, by have := j.isLt; have := a.isLt; have := b.isLt; omega⟩ =
        ⟨2 * ((j.val + 1) % 6) + b.val, by have := a.isLt; have := b.isLt; omega⟩ ∧
      liuEdgeOdd ⟨4 * j.val + 2 * a.val + b.val, by have := j.isLt; have := a.isLt; have := b.isLt; omega⟩ =
        ⟨2 * j.val + a.val, by have := j.isLt; have := a.isLt; omega⟩)) ∧
    liuEdgeGamma ⟨4 * j.val + 2 * a.val + b.val, by have := j.isLt; have := a.isLt; have := b.isLt; omega⟩ =
      (if j.val = 2 ∨ j.val = 3 ∨ j.val = 4 then 1 else 0) := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> decide

/-- Constructive Proposition 10 cone decomposition for any edge/opposite-pair valid potential `y`. -/
lemma prop10_decompose_y (y : Fin 12 → ℝ)
    (hEdge : ∀ e : Fin 24, 0 ≤ y (liuEdgeEven e) + y (liuEdgeOdd e) + (liuEdgeGamma e : ℝ))
    (hOpp : ∀ p : Fin 12, 0 ≤ y (liuOppEven p) + y (liuOppOdd p)) :
    ∃ (a0 a1 a2 : ℝ) (u : Fin 12 → ℝ),
      0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ a0 + a1 + a2 = 1 ∧ (∀ i, 0 ≤ u i) ∧
      ∀ e : Fin 24,
        liuX 0 e + ∑ i : Fin 12, liuR e i * y i =
          a0 * liuX 0 e + a1 * liuX 1 e + a2 * liuX 2 e + ∑ i : Fin 12, liuR e i * u i := by
  let m : Fin 6 → ℝ := fun j => min (y ⟨2 * j.val, by omega⟩) (y ⟨2 * j.val + 1, by omega⟩)
  have hm_le : ∀ (j : Fin 6) (b : ℕ) (hb : b < 2), m j ≤ y ⟨2 * j.val + b, by have := j.isLt; omega⟩ :=
    fun j b hb => by
      have hbi : b = 0 ∨ b = 1 := by omega
      rcases hbi with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  have hopp_pair : ∀ (s : ℕ) (hs : s < 3),
      0 ≤ m ⟨2 * s, by omega⟩ + m ⟨(2 * s + 3) % 6, by omega⟩ := fun s hs => by
    have hsum : ∀ a b : Fin 2, 0 ≤ y ⟨2 * (2 * s) + a.val, by have := a.isLt; omega⟩ +
        y ⟨2 * ((2 * s + 3) % 6) + b.val, by have := b.isLt; omega⟩ :=
      fun a b => by
        obtain ⟨hE, hO⟩ := liu_opp_of_cluster ⟨s, hs⟩ a b
        have hp := hOpp ⟨4 * s + 2 * a.val + b.val, by have := a.isLt; have := b.isLt; omega⟩
        rw [hE, hO] at hp; exact hp
    have h00 := hsum 0 0; have h01 := hsum 0 1; have h10 := hsum 1 0; have h11 := hsum 1 1
    simp only [Fin.val_zero, Fin.val_one, add_zero] at h00 h01 h10 h11
    dsimp only [m]
    rcases le_total (y ⟨2 * (2 * s), by omega⟩) (y ⟨2 * (2 * s) + 1, by omega⟩) with ha | ha <;>
      rcases le_total (y ⟨2 * ((2 * s + 3) % 6), by omega⟩) (y ⟨2 * ((2 * s + 3) % 6) + 1, by omega⟩) with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]; linarith
    · rw [min_eq_left ha, min_eq_right hb]; linarith
    · rw [min_eq_right ha, min_eq_left hb]; linarith
    · rw [min_eq_right ha, min_eq_right hb]; linarith
  have hedge_pair : ∀ (j : ℕ) (hj : j < 6),
      0 ≤ m ⟨j, by omega⟩ + m ⟨(j + 1) % 6, by omega⟩ + (if j = 2 ∨ j = 3 ∨ j = 4 then (1 : ℝ) else 0) :=
    fun j hj => by
      have hsum : ∀ a b : Fin 2,
          0 ≤ y ⟨2 * j + a.val, by have := a.isLt; omega⟩ +
            y ⟨2 * ((j + 1) % 6) + b.val, by have := b.isLt; omega⟩ +
            (if j = 2 ∨ j = 3 ∨ j = 4 then (1 : ℝ) else 0) := fun a b => by
        obtain ⟨hEO, hG⟩ := liu_edge_of_cluster ⟨j, hj⟩ a b
        have he := hEdge ⟨4 * j + 2 * a.val + b.val, by have := a.isLt; have := b.isLt; omega⟩
        rw [hG] at he
        have hgr : ((if j = 2 ∨ j = 3 ∨ j = 4 then (1 : ℤ) else 0 : ℤ) : ℝ) =
            if j = 2 ∨ j = 3 ∨ j = 4 then (1 : ℝ) else 0 := by split_ifs <;> simp
        rw [hgr] at he
        rcases hEO with ⟨hE, hO⟩ | ⟨hE, hO⟩ <;> rw [hE, hO] at he <;> linarith
      have hh00 := hsum 0 0; have hh01 := hsum 0 1; have hh10 := hsum 1 0; have hh11 := hsum 1 1
      simp only [Fin.val_zero, Fin.val_one, add_zero] at hh00 hh01 hh10 hh11
      dsimp only [m]
      rcases le_total (y ⟨2 * j, by omega⟩) (y ⟨2 * j + 1, by omega⟩) with ha | ha <;>
        rcases le_total (y ⟨2 * ((j + 1) % 6), by omega⟩) (y ⟨2 * ((j + 1) % 6) + 1, by omega⟩) with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]; linarith
      · rw [min_eq_left ha, min_eq_right hb]; linarith
      · rw [min_eq_right ha, min_eq_left hb]; linarith
      · rw [min_eq_right ha, min_eq_right hb]; linarith
  have hm03 : 0 ≤ m 0 + m 3 := hopp_pair 0 (by omega)
  have hm25 : 0 ≤ m 2 + m 5 := hopp_pair 1 (by omega)
  have hm41 : 0 ≤ m 4 + m 1 := hopp_pair 2 (by omega)
  have hm01 : 0 ≤ m 0 + m 1 := by simpa using hedge_pair 0 (by omega)
  have hm12 : 0 ≤ m 1 + m 2 := by simpa using hedge_pair 1 (by omega)
  have hm23 : 0 ≤ m 2 + m 3 + 1 := by simpa using hedge_pair 2 (by omega)
  have hm34 : 0 ≤ m 3 + m 4 + 1 := by simpa using hedge_pair 3 (by omega)
  have hm45 : 0 ≤ m 4 + m 5 + 1 := by simpa using hedge_pair 4 (by omega)
  have hm50 : 0 ≤ m 5 + m 0 := by simpa using hedge_pair 5 (by omega)
  let a := max (-m 2) (max (-m 0) (-m 4 - 1))
  have ha_lo : -m 2 ≤ a ∧ -m 0 ≤ a ∧ -m 4 - 1 ≤ a :=
    ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have ha_hi : a ≤ m 5 ∧ a ≤ m 1 ∧ a ≤ m 3 + 1 := by
    refine ⟨max_le (by linarith) (max_le (by linarith) (by linarith)),
      max_le (by linarith) (max_le (by linarith) (by linarith)),
      max_le (by linarith) (max_le (by linarith) (by linarith))⟩
  let a1 := max (0 : ℝ) (a - m 3)
  let a2 := max (0 : ℝ) (-m 4 - a)
  let a0 := 1 - a1 - a2
  have ha1_0 : 0 ≤ a1 := le_max_left _ _
  have ha2_0 : 0 ≤ a2 := le_max_left _ _
  have ha0_0 : 0 ≤ a0 := by
    dsimp only [a0, a1, a2]
    rcases max_cases (0 : ℝ) (a - m 3) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases (0 : ℝ) (-m 4 - a) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith [ha_lo.2.2, ha_hi.2.2]
  let u : Fin 12 → ℝ := fun i => y i - a1 * liuB 1 i - a2 * liuB 2 i + a * liuKappa i
  have hu_nonneg : ∀ i : Fin 12, 0 ≤ u i := fun i => by
    have hi_bounds : m ⟨i.val / 2, by omega⟩ ≤ y i := by
      have hdiv : y i = y ⟨2 * (i.val / 2) + i.val % 2, by omega⟩ :=
        congrArg y (Fin.ext (by simp; omega))
      rw [hdiv]
      exact hm_le ⟨i.val / 2, by omega⟩ (i.val % 2) (Nat.mod_lt _ (by norm_num))
    rcases max_cases (0 : ℝ) (a - m 3) with ⟨ha1_eq, ha1_b⟩ | ⟨ha1_eq, ha1_b⟩ <;>
      rcases max_cases (0 : ℝ) (-m 4 - a) with ⟨ha2_eq, ha2_b⟩ | ⟨ha2_eq, ha2_b⟩
    all_goals fin_cases i
    all_goals dsimp only [u, liuB, liuB_int, liuKappa, liuKappa_int]
    all_goals norm_num at hi_bounds ⊢
    all_goals linarith [ha_lo.1, ha_lo.2.1, ha_lo.2.2, ha_hi.1, ha_hi.2.1, ha_hi.2.2,
      ha1_eq, ha1_b, ha2_eq, ha2_b, hm03, hm25, hm41]
  refine ⟨a0, a1, a2, u, ha0_0, ha1_0, ha2_0, by dsimp [a0]; ring, hu_nonneg, fun e => ?_⟩
  have hX1 : liuX 1 e = liuX 0 e + ∑ i : Fin 12, liuR e i * liuB 1 i := by
    dsimp only [liuX, liuR, liuB]; exact_mod_cast liu_X_affine_eq 1 e
  have hX2 : liuX 2 e = liuX 0 e + ∑ i : Fin 12, liuR e i * liuB 2 i := by
    dsimp only [liuX, liuR, liuB]; exact_mod_cast liu_X_affine_eq 2 e
  have hRk : (∑ i : Fin 12, liuR e i * liuKappa i) = 0 := by
    dsimp only [liuR, liuKappa]; exact_mod_cast liu_R_kappa_zero e
  calc liuX 0 e + ∑ i : Fin 12, liuR e i * y i
      = (a0 + a1 + a2) * liuX 0 e + ∑ i : Fin 12, liuR e i * y i - a * ∑ i : Fin 12, liuR e i * liuKappa i := by
        rw [show a0 + a1 + a2 = 1 by dsimp [a0]; ring, one_mul, hRk, mul_zero, sub_zero]
    _ = a0 * liuX 0 e + a1 * (liuX 0 e + ∑ i, liuR e i * liuB 1 i) +
          a2 * (liuX 0 e + ∑ i, liuR e i * liuB 2 i) +
          ∑ i : Fin 12, liuR e i * (y i - a1 * liuB 1 i - a2 * liuB 2 i + a * liuKappa i) := by
        have hsum_eq : (∑ i : Fin 12, liuR e i * (y i - a1 * liuB 1 i - a2 * liuB 2 i + a * liuKappa i)) =
            (∑ i : Fin 12, liuR e i * y i) - a1 * (∑ i : Fin 12, liuR e i * liuB 1 i) -
            a2 * (∑ i : Fin 12, liuR e i * liuB 2 i) + a * (∑ i : Fin 12, liuR e i * liuKappa i) := by
          have hmul : ∀ (c : ℝ) (f : Fin 12 → ℝ), (∑ i : Fin 12, liuR e i * (c * f i)) = c * ∑ i, liuR e i * f i :=
            fun c f => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmul]
        rw [hsum_eq, hRk]; ring
    _ = a0 * liuX 0 e + a1 * liuX 1 e + a2 * liuX 2 e + ∑ i : Fin 12, liuR e i * u i := by
        rw [← hX1, ← hX2]

private lemma liu_M01_decomp_exists (L : ℕ) :
    ∃ a0 a1 a2 : Fin (Fintype.card (liuBipartiteSpec L).BinCode) → ℝ,
      ∃ u : Fin (Fintype.card (liuBipartiteSpec L).BinCode) → Fin 12 → ℝ,
      (∀ v, 0 ≤ a0 v ∧ 0 ≤ a1 v ∧ 0 ≤ a2 v ∧ a0 v + a1 v + a2 v = 1 ∧ (∀ i, 0 ≤ u v i) ∧
        ∀ e : Fin 24, liuEdgeSlack L e v =
          a0 v * liuX 0 e + a1 v * liuX 1 e + a2 v * liuX 2 e + ∑ i : Fin 12, liuR e i * u v i) := by
  have : Nonempty (liuBipartiteSpec L).BinCode :=
    (liuBipartiteSpec L).nonempty_binCode_of_binVerts (liu_binVerts_nonempty L)
  let eV := Fintype.equivFin (liuBipartiteSpec L).BinCode
  let yVert : Fin (Fintype.card (liuBipartiteSpec L).BinCode) → Fin 12 → ℝ := fun v =>
    yOfBlockSums L (fun u => (liuBipartiteSpec L).zSum (fun r => if (eV.symm v).1 r then 1 else 0) u)
  have hdecomp : ∀ v, ∃ (a0 a1 a2 : ℝ) (u : Fin 12 → ℝ),
      0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ a0 + a1 + a2 = 1 ∧ (∀ i, 0 ≤ u i) ∧
      ∀ e : Fin 24, liuEdgeSlack L e v =
        a0 * liuX 0 e + a1 * liuX 1 e + a2 * liuX 2 e + ∑ i : Fin 12, liuR e i * u i := fun v => by
    let x : Fin (liuBipartiteSpec L).D0 → ℝ := fun r => if (eV.symm v).1 r then 1 else 0
    have hx_mem : x ∈ (liuBipartiteSpec L).polySet01 := (eV.symm v).2
    let zBlk : Fin 11 → Fin (2 * L + 4) → ℝ := fun u s => x ((liuBipartiteSpec L).zIdx u s)
    let wBlk : Fin 12 → Fin (2 * L + 6) → ℝ := fun p s => x ((liuBipartiteSpec L).wIdx p s)
    have hmk : x = mkLiuVec L zBlk wBlk := by
      funext r; revert r
      refine (liuBipartiteSpec L).fin_D0_cases (fun u s => ?_) (fun p s => ?_)
      · dsimp only [mkLiuVec, BipartiteBinarySpec.zIdx, liuBipartiteSpec]
        rw [Equiv.symm_apply_apply, Sum.elim_inl, Equiv.symm_apply_apply]; rfl
      · dsimp only [mkLiuVec, BipartiteBinarySpec.wIdx, liuBipartiteSpec]
        rw [Equiv.symm_apply_apply, Sum.elim_inr, Equiv.symm_apply_apply]; rfl
    have hx_eq : mkLiuVec L zBlk wBlk ∈ (liuBipartiteSpec L).polySet01 := hmk ▸ hx_mem
    have hz01 : ∀ u s, 0 ≤ zBlk u s ∧ zBlk u s ≤ 1 := fun u s => by
      dsimp only [zBlk, x]; split_ifs <;> norm_num
    have hw01 : ∀ p s, 0 ≤ wBlk p s ∧ wBlk p s ≤ 1 := fun p s => by
      dsimp only [wBlk, x]; split_ifs <;> norm_num
    obtain ⟨hOpp_w, hEdge⟩ := (mkLiuVec_mem_polySet01_iff L zBlk wBlk hz01 hw01).mp hx_eq
    have hy_same : yVert v = yOfBlockSums L (fun u => ∑ s, zBlk u s) := rfl
    have hOpp : ∀ p, 0 ≤ yVert v (liuOppEven p) + yVert v (liuOppOdd p) := fun p => by
      rw [hy_same, hOpp_w p]; exact Finset.sum_nonneg fun s _ => (hw01 p s).1
    obtain ⟨a0, a1, a2, u, ha0, ha1, ha2, hsum1, hu0, hX⟩ :=
      prop10_decompose_y (yVert v) (by rw [hy_same]; exact hEdge) hOpp
    refine ⟨a0, a1, a2, u, ha0, ha1, ha2, hsum1, hu0, fun e => ?_⟩
    have hsl := (liuBipartiteSpec L).fullDimRep_edgeSlack_eq (liu_binVerts_nonempty L)
      (((liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L)).vert v) e
    have hl : (liuBipartiteSpec L).liftFull (((liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L)).vert v) = x :=
      (liuBipartiteSpec L).liftFull_projFull_of_mem x hx_mem
    change liuEdgeSlack L e v = _ at hsl
    rw [← (liuBipartiteSpec L).zSum_liftFull, ← (liuBipartiteSpec L).optZSum_liftFull] at hsl
    rw [hl] at hsl
    have hX0 : (∑ i : Fin 12, liuR e i * yVert v i) = liuEdgeSlack L e v - liuX 0 e := by
      have hev : (liuBipartiteSpec L).zSum x ((liuBipartiteSpec L).ubEven e) =
          yVert v (liuEdgeEven e) + ((L : ℝ) + 2) := by
        dsimp only [liuBipartiteSpec, yVert, yOfBlockSums]
        simp only [liu_even_edges_ne_v0 e, ite_false]; ring
      have hod : (liuBipartiteSpec L).optZSum x ((liuBipartiteSpec L).ubOdd e) =
          yVert v (liuEdgeOdd e) + (if liuEdgeOdd e = liuV0 then 0 else (L : ℝ) + 2) := by
        dsimp only [liuBipartiteSpec, yVert, yOfBlockSums]
        by_cases h10 : liuEdgeOdd e = liuV0
        · simp [BipartiteBinarySpec.optZSum, h10]
        · simp only [h10, ite_false, BipartiteBinarySpec.optZSum]; ring
      have hru : ((liuBipartiteSpec L).rhsUb e : ℝ) = ((L : ℝ) + 2) +
          (if liuEdgeOdd e = liuV0 then 0 else (L : ℝ) + 2) - (liuEdgeGamma e : ℝ) := by
        dsimp only [liuBipartiteSpec]; push_cast; split_ifs <;> simp
      have hX0_val : liuX 0 e = (liuEdgeGamma e : ℝ) := by
        dsimp only [liuX, liuX_int, liuEdgeType, liuEdgeGamma]; simp
      have hR_sum : (∑ i : Fin 12, liuR e i * yVert v i) = yVert v (liuEdgeEven e) + yVert v (liuEdgeOdd e) := by
        have hdis : ∀ i : Fin 12, liuR e i = (if i = liuEdgeEven e then 1 else 0) +
            if i = liuEdgeOdd e then 1 else 0 := fun i => by
          have : liuEdgeEven e ≠ liuEdgeOdd e := by
            have := liu_edge_parity e; intro h; rw [h] at this; rw [this.2] at this; cases this.1
          dsimp only [liuR, liuR_int]
          by_cases he1 : liuEdgeEven e = i <;> by_cases he2 : liuEdgeOdd e = i
          · exact False.elim (this (he1.trans he2.symm))
          · subst he1; simp [this, Ne.symm this]
          · subst he2; simp [this, Ne.symm this]
          · simp [he1, he2, Ne.symm he1, Ne.symm he2]
        simp_rw [hdis, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hR_sum, hsl, hev, hod, hru, hX0_val]; ring
    linarith [hX e]
  choose a0 a1 a2 u ha0 ha1 ha2 hsum1 hu0 hM using hdecomp
  exact ⟨a0, a1, a2, u, fun v => ⟨ha0 v, ha1 v, ha2 v, hsum1 v, hu0 v, hM v⟩⟩

private lemma sum_R_pair_eq (e : Fin 24) (p q : Fin 12) (hpq : p ≠ q) (a : ℝ) :
    (∑ i : Fin 12, liuR e i * (if i = p ∨ i = q then a else 0)) = a * (liuR e p + liuR e q) := by
  have h : ∀ i : Fin 12, liuR e i * (if i = p ∨ i = q then a else 0) =
      (if i = p then liuR e i * a else 0) + (if i = q then liuR e i * a else 0) := fun i => by
    by_cases h1 : i = p <;> by_cases h2 : i = q
    · exact False.elim (hpq (h1.symm.trans h2))
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

/-- Single-copy upper bound `nonnegRank (liuEdgeSlack L) ≤ 14` for ALL `L : ℕ`. -/
theorem liu_M01_nonnegRank_le_14 (L : ℕ) : nonnegRank (liuEdgeSlack L) ≤ 14 := by
  obtain ⟨a0, a1, a2, u, hdec⟩ := liu_M01_decomp_exists L
  let e14 : Fin 12 ⊕ Fin 2 ≃ Fin 14 := finSumFinEquiv (m := 12) (n := 2)
  let U : Matrix (Fin 14) (Fin 24) ℝ := fun k e =>
    (e14.symm k).elim (fun i => liuR e i) (fun s => liuA ⟨s.val, by omega⟩ e)
  let V : Matrix (Fin 14) (Fin (Fintype.card (liuBipartiteSpec L).BinCode)) ℝ := fun k v =>
    (e14.symm k).elim
      (fun i => u v i + (if i = 8 ∨ i = 9 then a0 v else 0) +
        (if i = 10 ∨ i = 11 then a1 v else 0) + (if i = 4 ∨ i = 5 then a2 v else 0))
      (fun s => if s = 0 then a1 v + a2 v else a0 v)
  refine nonnegRank_le_of_fact ⟨U, V, ?_, ?_, ?_⟩
  · intro k e; dsimp only [U]
    rcases e14.symm k with i | s
    · exact liuR_nonneg e i
    · exact liuA_nonneg _ e
  · intro k v; dsimp only [V]; obtain ⟨ha0, ha1, ha2, _, hu0, _⟩ := hdec v
    rcases e14.symm k with i | s
    · simp only [Sum.elim_inl]
      linarith [hu0 i, show (0 : ℝ) ≤ if i = 8 ∨ i = 9 then a0 v else 0 by split_ifs <;> linarith,
        show (0 : ℝ) ≤ if i = 10 ∨ i = 11 then a1 v else 0 by split_ifs <;> linarith,
        show (0 : ℝ) ≤ if i = 4 ∨ i = 5 then a2 v else 0 by split_ifs <;> linarith]
    · simp only [Sum.elim_inr]; split_ifs <;> linarith
  · intro e v; obtain ⟨_, _, _, _, _, hM⟩ := hdec v
    rw [← Equiv.sum_comp e14, Fintype.sum_sum_type, Fin.sum_univ_two]
    have hL0 : liuX 0 e = liuA 1 e + liuR e 8 + liuR e 9 := by
      dsimp only [liuX, liuA, liuR]; have h := liu_lemma7_14_eq 0 e; dsimp only at h; exact_mod_cast h
    have hL1 : liuX 1 e = liuA 0 e + liuR e 10 + liuR e 11 := by
      dsimp only [liuX, liuA, liuR]; have h := liu_lemma7_14_eq 1 e; dsimp only at h; exact_mod_cast h
    have hL2 : liuX 2 e = liuA 0 e + liuR e 4 + liuR e 5 := by
      dsimp only [liuX, liuA, liuR]; have h := liu_lemma7_14_eq 2 e; dsimp only at h; exact_mod_cast h
    have hs1 : (∑ i : Fin 12, U (e14 (Sum.inl i)) e * V (e14 (Sum.inl i)) v) =
        (∑ i : Fin 12, liuR e i * u v i) +
        a0 v * (liuR e 8 + liuR e 9) + a1 v * (liuR e 10 + liuR e 11) + a2 v * (liuR e 4 + liuR e 5) := by
      have hterm : ∀ i : Fin 12,
          U (e14 (Sum.inl i)) e * V (e14 (Sum.inl i)) v =
          liuR e i * u v i + liuR e i * (if i = 8 ∨ i = 9 then a0 v else 0) +
          liuR e i * (if i = 10 ∨ i = 11 then a1 v else 0) +
          liuR e i * (if i = 4 ∨ i = 5 then a2 v else 0) := fun i => by
        dsimp only [U, V]; rw [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inl]; ring
      simp_rw [hterm, Finset.sum_add_distrib,
        sum_R_pair_eq e 8 9 (by decide) (a0 v),
        sum_R_pair_eq e 10 11 (by decide) (a1 v),
        sum_R_pair_eq e 4 5 (by decide) (a2 v)]
    have hs2 : U (e14 (Sum.inr 0)) e * V (e14 (Sum.inr 0)) v +
        U (e14 (Sum.inr 1)) e * V (e14 (Sum.inr 1)) v =
        liuA 0 e * (a1 v + a2 v) + liuA 1 e * a0 v := by
      dsimp only [U, V]; simp [Equiv.symm_apply_apply]
    rw [hs1, hs2, hM e, hL0, hL1, hL2]; ring

private lemma sum3_ite_commonS_eq (a b : Fin 3 → ℝ) (f : Fin 3 → ℝ) :
    (∑ s : Fin 3, f s * ∑ t₁ : Fin 3, ∑ t₂ : Fin 3, if liuCommonS t₁ t₂ = s then a t₁ * b t₂ else 0) =
      ∑ t₁ : Fin 3, ∑ t₂ : Fin 3, (a t₁ * b t₂) * f (liuCommonS t₁ t₂) := by
  have h1 : ∀ s : Fin 3, (f s * ∑ t₁ : Fin 3, ∑ t₂ : Fin 3, if liuCommonS t₁ t₂ = s then a t₁ * b t₂ else 0) =
      ∑ t₁ : Fin 3, ∑ t₂ : Fin 3, if liuCommonS t₁ t₂ = s then (a t₁ * b t₂) * f (liuCommonS t₁ t₂) else 0 := fun s => by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => by
      split_ifs with hs
      · rw [hs, mul_comm]
      · simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₂ _ => by simp

/-- Cartesian-square upper bound `nonnegRank (liuEdgeSlack L ⊗_1 liuEdgeSlack L) ≤ 27` for ALL `L : ℕ`. -/
theorem liu_M01_sq_nonnegRank_le_27 (L : ℕ) :
    nonnegRank (oneProduct (liuEdgeSlack L) (liuEdgeSlack L)) ≤ 27 := by
  obtain ⟨a0, a1, a2, u, hdec⟩ := liu_M01_decomp_exists L
  let α : Fin (Fintype.card (liuBipartiteSpec L).BinCode) → Fin 3 → ℝ := fun v t =>
    match t with | 0 => a0 v | 1 => a1 v | 2 => a2 v
  have hα_pos : ∀ v t, 0 ≤ α v t := fun v t => by
    fin_cases t <;> [exact (hdec v).1; exact (hdec v).2.1; exact (hdec v).2.2.1]
  have hα_sum : ∀ v, (∑ t : Fin 3, α v t) = 1 := fun v => by
    rw [Fin.sum_univ_three]; exact (hdec v).2.2.2.1
  let e27 : ((Fin 12 ⊕ Fin 12) ⊕ Fin 3) ≃ Fin 27 :=
    ((Equiv.sumCongr (finSumFinEquiv (m := 12) (n := 12)) (Equiv.refl (Fin 3))).trans
      (finSumFinEquiv (m := 24) (n := 3)))
  let U : Matrix (Fin 27) (Fin 24 ⊕ Fin 24) ℝ := fun k r =>
    (e27.symm k).elim
      (fun p => p.elim (fun i => r.elim (fun e₁ => liuR e₁ i) (fun _ => 0))
        (fun i => r.elim (fun _ => 0) (fun e₂ => liuR e₂ i)))
      (fun s => r.elim (fun e₁ => liuA s e₁) (fun e₂ => liuA s e₂))
  let V : Matrix (Fin 27) (Fin (Fintype.card (liuBipartiteSpec L).BinCode) ×
      Fin (Fintype.card (liuBipartiteSpec L).BinCode)) ℝ := fun k q =>
    (e27.symm k).elim
      (fun p => p.elim
        (fun i => u q.1 i + ∑ t₁ : Fin 3, ∑ t₂ : Fin 3,
          α q.1 t₁ * α q.2 t₂ * (liuStarCoeff t₁ (liuCommonS t₁ t₂) i : ℝ))
        (fun i => u q.2 i + ∑ t₁ : Fin 3, ∑ t₂ : Fin 3,
          α q.1 t₁ * α q.2 t₂ * (liuStarCoeff t₂ (liuCommonS t₁ t₂) i : ℝ)))
      (fun s => ∑ t₁ : Fin 3, ∑ t₂ : Fin 3,
        if liuCommonS t₁ t₂ = s then α q.1 t₁ * α q.2 t₂ else 0)
  refine nonnegRank_le_of_fact ⟨U, V, ?_, ?_, ?_⟩
  · intro k r; dsimp only [U]
    rcases e27.symm k with (i | i) | s <;> rcases r with e₁ | e₂
    · exact liuR_nonneg e₁ i
    · exact le_refl 0
    · exact le_refl 0
    · exact liuR_nonneg e₂ i
    · exact liuA_nonneg s e₁
    · exact liuA_nonneg s e₂
  · intro k ⟨v₁, v₂⟩; dsimp only [V]
    rcases e27.symm k with (i | i) | s
    · refine add_nonneg ((hdec v₁).2.2.2.2.1 i) (Finset.sum_nonneg fun t₁ _ => Finset.sum_nonneg fun t₂ _ =>
        mul_nonneg (mul_nonneg (hα_pos v₁ t₁) (hα_pos v₂ t₂)) (by exact_mod_cast liu_starCoeff_nonneg _ _ i))
    · refine add_nonneg ((hdec v₂).2.2.2.2.1 i) (Finset.sum_nonneg fun t₁ _ => Finset.sum_nonneg fun t₂ _ =>
        mul_nonneg (mul_nonneg (hα_pos v₁ t₁) (hα_pos v₂ t₂)) (by exact_mod_cast liu_starCoeff_nonneg _ _ i))
    · exact Finset.sum_nonneg fun t₁ _ => Finset.sum_nonneg fun t₂ _ => by
        split_ifs
        · exact mul_nonneg (hα_pos v₁ t₁) (hα_pos v₂ t₂)
        · exact le_refl 0
  · intro r ⟨v₁, v₂⟩
    rw [← Equiv.sum_comp e27, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hL27 : ∀ t s : Fin 3, t ≠ s → ∀ e : Fin 24,
        liuX t e = liuA s e + ∑ i : Fin 12, liuR e i * (liuStarCoeff t s i : ℝ) := fun t s hts e => by
      have h := liu_lemma7_27_eq t s hts e
      have hr : (liuX_int t e : ℝ) = ((liuA_int s e + ∑ i : Fin 12, liuStarCoeff t s i * liuR_int e i : ℤ) : ℝ) := by
        exact_mod_cast h
      dsimp only [liuX, liuA, liuR]; rw [hr]; push_cast
      simp_rw [mul_comm (liuR_int e _ : ℝ)]
    rcases r with e₁ | e₂
    · have h2 : (∑ i : Fin 12, U (e27 (Sum.inl (Sum.inr i))) (Sum.inl e₁) *
          V (e27 (Sum.inl (Sum.inr i))) (v₁, v₂)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [U]; rw [Equiv.symm_apply_apply]; simp
      have h1 : (∑ i : Fin 12, U (e27 (Sum.inl (Sum.inl i))) (Sum.inl e₁) *
          V (e27 (Sum.inl (Sum.inl i))) (v₁, v₂)) =
          (∑ i : Fin 12, liuR e₁ i * u v₁ i) + ∑ t₁ : Fin 3, ∑ t₂ : Fin 3,
            (α v₁ t₁ * α v₂ t₂) * ∑ i : Fin 12, liuR e₁ i * (liuStarCoeff t₁ (liuCommonS t₁ t₂) i : ℝ) := by
        have ht : ∀ i : Fin 12, U (e27 (Sum.inl (Sum.inl i))) (Sum.inl e₁) *
            V (e27 (Sum.inl (Sum.inl i))) (v₁, v₂) =
            liuR e₁ i * u v₁ i + ∑ t₁ : Fin 3, ∑ t₂ : Fin 3,
              (α v₁ t₁ * α v₂ t₂) * (liuR e₁ i * (liuStarCoeff t₁ (liuCommonS t₁ t₂) i : ℝ)) := fun i => by
          dsimp only [U, V]; rw [Equiv.symm_apply_apply]
          simp only [Sum.elim_inl, Finset.mul_sum, mul_add]
          congr 1; refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => by ring
        simp_rw [ht, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₂ _ => by rw [← Finset.mul_sum]
      have h3 : (∑ s : Fin 3, U (e27 (Sum.inr s)) (Sum.inl e₁) * V (e27 (Sum.inr s)) (v₁, v₂)) =
          ∑ t₁ : Fin 3, ∑ t₂ : Fin 3, (α v₁ t₁ * α v₂ t₂) * liuA (liuCommonS t₁ t₂) e₁ := by
        have ht : ∀ s : Fin 3, U (e27 (Sum.inr s)) (Sum.inl e₁) * V (e27 (Sum.inr s)) (v₁, v₂) =
            liuA s e₁ * ∑ t₁ : Fin 3, ∑ t₂ : Fin 3,
              if liuCommonS t₁ t₂ = s then α v₁ t₁ * α v₂ t₂ else 0 := fun s => by
          dsimp only [U, V]; rw [Equiv.symm_apply_apply]
          simp only [Sum.elim_inr, Sum.elim_inl]
        simp_rw [ht]
        exact sum3_ite_commonS_eq (α v₁) (α v₂) (fun s => liuA s e₁)
      rw [h1, h2, h3, add_zero, add_assoc]
      have hcomb : (∑ t₁ : Fin 3, ∑ t₂ : Fin 3, (α v₁ t₁ * α v₂ t₂) *
          ∑ i : Fin 12, liuR e₁ i * (liuStarCoeff t₁ (liuCommonS t₁ t₂) i : ℝ)) +
          ∑ t₁ : Fin 3, ∑ t₂ : Fin 3, (α v₁ t₁ * α v₂ t₂) * liuA (liuCommonS t₁ t₂) e₁ =
          ∑ t₁ : Fin 3, α v₁ t₁ * liuX t₁ e₁ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        calc (∑ t₂ : Fin 3, ((α v₁ t₁ * α v₂ t₂) *
              (∑ i : Fin 12, liuR e₁ i * (liuStarCoeff t₁ (liuCommonS t₁ t₂) i : ℝ)) +
              (α v₁ t₁ * α v₂ t₂) * liuA (liuCommonS t₁ t₂) e₁))
            = ∑ t₂ : Fin 3, (α v₁ t₁ * liuX t₁ e₁) * α v₂ t₂ := Finset.sum_congr rfl fun t₂ _ => by
              have hs := hL27 t₁ (liuCommonS t₁ t₂) (liu_commonS_ne t₁ t₂).1.symm e₁
              rw [← mul_add, add_comm _ (liuA _ e₁), ← hs]; ring
          _ = α v₁ t₁ * liuX t₁ e₁ := by rw [← Finset.mul_sum, hα_sum v₂, mul_one]
      have hd_eq : (∑ t₁ : Fin 3, α v₁ t₁ * liuX t₁ e₁) = a0 v₁ * liuX 0 e₁ + a1 v₁ * liuX 1 e₁ + a2 v₁ * liuX 2 e₁ := by
        rw [Fin.sum_univ_three]
      rw [hcomb, hd_eq, add_comm]; simp only [oneProduct, Sum.elim_inl]; exact ((hdec v₁).2.2.2.2.2 e₁).symm
    · have h1 : (∑ i : Fin 12, U (e27 (Sum.inl (Sum.inl i))) (Sum.inr e₂) *
          V (e27 (Sum.inl (Sum.inl i))) (v₁, v₂)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [U]; rw [Equiv.symm_apply_apply]; simp
      have h2 : (∑ i : Fin 12, U (e27 (Sum.inl (Sum.inr i))) (Sum.inr e₂) *
          V (e27 (Sum.inl (Sum.inr i))) (v₁, v₂)) =
          (∑ i : Fin 12, liuR e₂ i * u v₂ i) + ∑ t₁ : Fin 3, ∑ t₂ : Fin 3,
            (α v₁ t₁ * α v₂ t₂) * ∑ i : Fin 12, liuR e₂ i * (liuStarCoeff t₂ (liuCommonS t₁ t₂) i : ℝ) := by
        have ht : ∀ i : Fin 12, U (e27 (Sum.inl (Sum.inr i))) (Sum.inr e₂) *
            V (e27 (Sum.inl (Sum.inr i))) (v₁, v₂) =
            liuR e₂ i * u v₂ i + ∑ t₁ : Fin 3, ∑ t₂ : Fin 3,
              (α v₁ t₁ * α v₂ t₂) * (liuR e₂ i * (liuStarCoeff t₂ (liuCommonS t₁ t₂) i : ℝ)) := fun i => by
          dsimp only [U, V]; rw [Equiv.symm_apply_apply]
          simp only [Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, mul_add]
          congr 1; refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => by ring
        simp_rw [ht, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₂ _ => by rw [← Finset.mul_sum]
      have h3 : (∑ s : Fin 3, U (e27 (Sum.inr s)) (Sum.inr e₂) * V (e27 (Sum.inr s)) (v₁, v₂)) =
          ∑ t₁ : Fin 3, ∑ t₂ : Fin 3, (α v₁ t₁ * α v₂ t₂) * liuA (liuCommonS t₁ t₂) e₂ := by
        have ht : ∀ s : Fin 3, U (e27 (Sum.inr s)) (Sum.inr e₂) * V (e27 (Sum.inr s)) (v₁, v₂) =
            liuA s e₂ * ∑ t₁ : Fin 3, ∑ t₂ : Fin 3,
              if liuCommonS t₁ t₂ = s then α v₁ t₁ * α v₂ t₂ else 0 := fun s => by
          dsimp only [U, V]; rw [Equiv.symm_apply_apply]
          simp only [Sum.elim_inr]
        simp_rw [ht]
        exact sum3_ite_commonS_eq (α v₁) (α v₂) (fun s => liuA s e₂)
      rw [h1, h2, h3, zero_add, add_assoc]
      have hcomb : (∑ t₁ : Fin 3, ∑ t₂ : Fin 3, (α v₁ t₁ * α v₂ t₂) *
          ∑ i : Fin 12, liuR e₂ i * (liuStarCoeff t₂ (liuCommonS t₁ t₂) i : ℝ)) +
          ∑ t₁ : Fin 3, ∑ t₂ : Fin 3, (α v₁ t₁ * α v₂ t₂) * liuA (liuCommonS t₁ t₂) e₂ =
          ∑ t₂ : Fin 3, α v₂ t₂ * liuX t₂ e₂ := by
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := Finset.univ)
          (f := fun t₁ t₂ => (α v₁ t₁ * α v₂ t₂) * ∑ i, liuR e₂ i * (liuStarCoeff t₂ (liuCommonS t₁ t₂) i : ℝ)),
          Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := Finset.univ)
            (f := fun t₁ t₂ => (α v₁ t₁ * α v₂ t₂) * liuA (liuCommonS t₁ t₂) e₂),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t₂ _ => ?_
        rw [← Finset.sum_add_distrib]
        calc (∑ t₁ : Fin 3, ((α v₁ t₁ * α v₂ t₂) *
              (∑ i : Fin 12, liuR e₂ i * (liuStarCoeff t₂ (liuCommonS t₁ t₂) i : ℝ)) +
              (α v₁ t₁ * α v₂ t₂) * liuA (liuCommonS t₁ t₂) e₂))
            = ∑ t₁ : Fin 3, (α v₂ t₂ * liuX t₂ e₂) * α v₁ t₁ := Finset.sum_congr rfl fun t₁ _ => by
              have hs := hL27 t₂ (liuCommonS t₁ t₂) (liu_commonS_ne t₁ t₂).2.symm e₂
              rw [← mul_add, add_comm _ (liuA _ e₂), ← hs]; ring
          _ = α v₂ t₂ * liuX t₂ e₂ := by rw [← Finset.mul_sum, hα_sum v₁, mul_one]
      have hd_eq : (∑ t₂ : Fin 3, α v₂ t₂ * liuX t₂ e₂) = a0 v₂ * liuX 0 e₂ + a1 v₂ * liuX 1 e₂ + a2 v₂ * liuX 2 e₂ := by
        rw [Fin.sum_univ_three]
      rw [hcomb, hd_eq, add_comm]; simp only [oneProduct, Sum.elim_inr]; exact ((hdec v₂).2.2.2.2.2 e₂).symm

end LiuSpecAndProp10Section

section LiuFacetWitnessesSection

/-- Uniform-block point inside `[0,1]^{D_0(L)}` determined by 12 node potentials `y`. -/
noncomputable def mkUnifLiu (L : ℕ) (y : Fin 12 → ℝ) : Fin (liuBipartiteSpec L).D0 → ℝ :=
  mkLiuVec L
    (fun u _ => (y (freeToNode u) + ((L : ℝ) + 2)) / ((2 * L + 4 : ℕ) : ℝ))
    (fun p _ => (y (liuOppEven p) + y (liuOppOdd p)) / ((2 * L + 6 : ℕ) : ℝ))

private lemma mkUnifLiu_props (L : ℕ) (y : Fin 12 → ℝ) (hy0 : y liuV0 = 0)
    (hz : ∀ u : Fin 11, 0 < y (freeToNode u) + ((L : ℝ) + 2) ∧
      y (freeToNode u) + ((L : ℝ) + 2) < ((2 * L + 4 : ℕ) : ℝ))
    (hw : ∀ p : Fin 12, 0 < y (liuOppEven p) + y (liuOppOdd p) ∧
      y (liuOppEven p) + y (liuOppOdd p) < ((2 * L + 6 : ℕ) : ℝ))
    (he : ∀ e : Fin 24, 0 ≤ y (liuEdgeEven e) + y (liuEdgeOdd e) + (liuEdgeGamma e : ℝ)) :
    let P := (liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L)
    let u := (liuBipartiteSpec L).projFull (mkUnifLiu L y)
    u ∈ P.polySet ∧
    (∀ e : Fin 24, P.b (finSumFinEquiv (Sum.inl e)) - ∑ j, P.A (finSumFinEquiv (Sum.inl e)) j * u j =
      y (liuEdgeEven e) + y (liuEdgeOdd e) + (liuEdgeGamma e : ℝ)) ∧
    (∀ k : Fin (2 * (liuBipartiteSpec L).D0),
      0 < P.b (finSumFinEquiv (Sum.inr k)) - ∑ j, P.A (finSumFinEquiv (Sum.inr k)) j * u j) := by
  intro P u
  let KzR : ℝ := ((2 * L + 4 : ℕ) : ℝ)
  let KwR : ℝ := ((2 * L + 6 : ℕ) : ℝ)
  have hKz_pos : 0 < KzR := by dsimp only [KzR]; positivity
  have hKw_pos : 0 < KwR := by dsimp only [KwR]; positivity
  let zBlk : Fin 11 → Fin (2 * L + 4) → ℝ := fun n _ => (y (freeToNode n) + ((L : ℝ) + 2)) / KzR
  let wBlk : Fin 12 → Fin (2 * L + 6) → ℝ := fun p _ => (y (liuOppEven p) + y (liuOppOdd p)) / KwR
  have hmk : mkUnifLiu L y = mkLiuVec L zBlk wBlk := rfl
  have hz_open : ∀ n s, 0 < zBlk n s ∧ zBlk n s < 1 := fun n _ =>
    ⟨div_pos (hz n).1 hKz_pos, (div_lt_one hKz_pos).mpr (hz n).2⟩
  have hw_open : ∀ p s, 0 < wBlk p s ∧ wBlk p s < 1 := fun p _ =>
    ⟨div_pos (hw p).1 hKw_pos, (div_lt_one hKw_pos).mpr (hw p).2⟩
  have hz01 : ∀ n s, 0 ≤ zBlk n s ∧ zBlk n s ≤ 1 := fun n s => ⟨(hz_open n s).1.le, (hz_open n s).2.le⟩
  have hw01 : ∀ p s, 0 ≤ wBlk p s ∧ wBlk p s ≤ 1 := fun p s => ⟨(hw_open p s).1.le, (hw_open p s).2.le⟩
  have hz_sum : ∀ n : Fin 11, (∑ s : Fin (2 * L + 4), zBlk n s) = y (freeToNode n) + ((L : ℝ) + 2) := by
    intro n
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hKz_pos.ne'
  have hw_sum : ∀ p : Fin 12, (∑ s : Fin (2 * L + 6), wBlk p s) = y (liuOppEven p) + y (liuOppOdd p) := by
    intro p
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hKw_pos.ne'
  have hy_eq : ∀ w : Fin 12, yOfBlockSums L (fun n => ∑ s, zBlk n s) w = y w := fun w => by
    dsimp only [yOfBlockSums]
    by_cases hwv : w = liuV0
    · subst hwv; simp [hy0]
    · simp only [hwv, ite_false, hz_sum, liu_freeToNode_nodeToFree w hwv]; ring
  have hx_mem : mkUnifLiu L y ∈ (liuBipartiteSpec L).polySet01 := by
    rw [hmk, mkLiuVec_mem_polySet01_iff L zBlk wBlk hz01 hw01]
    exact ⟨fun p => by rw [hy_eq, hy_eq, hw_sum], fun e => by rw [hy_eq, hy_eq]; exact he e⟩
  have hx_open : ∀ r : Fin (liuBipartiteSpec L).D0, 0 < mkUnifLiu L y r ∧ mkUnifLiu L y r < 1 := fun r => by
    rw [hmk]; dsimp only [mkLiuVec]
    rcases finSumFinEquiv.symm r with a | b
    · exact hz_open (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
    · exact hw_open (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2
  have hlift : (liuBipartiteSpec L).liftFull u = mkUnifLiu L y :=
    (liuBipartiteSpec L).liftFull_projFull_of_mem _ hx_mem
  have hedge : ∀ e : Fin 24,
      P.b (finSumFinEquiv (Sum.inl e)) - ∑ j, P.A (finSumFinEquiv (Sum.inl e)) j * u j =
        y (liuEdgeEven e) + y (liuEdgeOdd e) + (liuEdgeGamma e : ℝ) := fun e => by
    have hs := (liuBipartiteSpec L).fullDimRep_edgeSlack_eq (liu_binVerts_nonempty L) u e
    rw [← (liuBipartiteSpec L).zSum_liftFull, ← (liuBipartiteSpec L).optZSum_liftFull, hlift] at hs
    have hev : (liuBipartiteSpec L).zSum (mkLiuVec L zBlk wBlk) ((liuBipartiteSpec L).ubEven e) =
        y (liuEdgeEven e) + ((L : ℝ) + 2) := by
      dsimp only [liuBipartiteSpec]; rw [mkLiuVec_zSum, hz_sum, liu_freeToNode_nodeToFree _ (liu_even_edges_ne_v0 e)]
    have hod : (liuBipartiteSpec L).optZSum (mkLiuVec L zBlk wBlk) ((liuBipartiteSpec L).ubOdd e) =
        y (liuEdgeOdd e) + (if liuEdgeOdd e = liuV0 then 0 else (L : ℝ) + 2) := by
      dsimp only [liuBipartiteSpec]
      by_cases h10 : liuEdgeOdd e = liuV0
      · simp [BipartiteBinarySpec.optZSum, h10, hy0]
      · simp only [BipartiteBinarySpec.optZSum, h10, ite_false]
        rw [mkLiuVec_zSum, hz_sum, liu_freeToNode_nodeToFree _ h10]
    have hru : ((liuBipartiteSpec L).rhsUb e : ℝ) = ((L : ℝ) + 2) +
        (if liuEdgeOdd e = liuV0 then 0 else (L : ℝ) + 2) - (liuEdgeGamma e : ℝ) := by
      dsimp only [liuBipartiteSpec]; push_cast; split_ifs <;> simp
    rw [hs, hmk, hev, hod, hru]; ring
  have hcube : ∀ k : Fin (2 * (liuBipartiteSpec L).D0),
      0 < P.b (finSumFinEquiv (Sum.inr k)) - ∑ j, P.A (finSumFinEquiv (Sum.inr k)) j * u j := fun k => by
    have hc := (liuBipartiteSpec L).fullDimRep_cubeSlack_eq (liu_binVerts_nonempty L) u k
    rw [hlift] at hc
    rw [hc]
    have ho := hx_open ⟨k.val / 2, by have := k.isLt; omega⟩
    split_ifs <;> linarith [ho.1, ho.2]
  have hmem : u ∈ P.polySet := fun i => by
    have hi := (finSumFinEquiv.apply_symm_apply i).symm
    rw [hi]
    rcases finSumFinEquiv.symm i with e | k
    · have := hedge e; linarith [he e]
    · have := hcube k; linarith
  exact ⟨hmem, hedge, hcube⟩

/-- Strict interiority witness `y_half` for `fullDimRep` of `Q_{01}(L)` for ALL `L : ℕ`. -/
theorem liuFullDim_strict_interior (L : ℕ) :
    HasStrictInterior ((liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L)) := by
  let yHalf : Fin 12 → ℝ := fun w => if w = liuV0 then 0 else (1 / 2 : ℝ)
  have hy0 : yHalf liuV0 = 0 := by simp [yHalf]
  have hz : ∀ u : Fin 11, 0 < yHalf (freeToNode u) + ((L : ℝ) + 2) ∧
      yHalf (freeToNode u) + ((L : ℝ) + 2) < ((2 * L + 4 : ℕ) : ℝ) := fun u => by
    dsimp only [yHalf]; simp only [liu_freeToNode_ne_v0 u, ite_false]; push_cast; constructor <;> linarith
  have hw : ∀ p : Fin 12, 0 < yHalf (liuOppEven p) + yHalf (liuOppOdd p) ∧
      yHalf (liuOppEven p) + yHalf (liuOppOdd p) < ((2 * L + 6 : ℕ) : ℝ) := fun p => by
    dsimp only [yHalf]; simp only [liu_opp_even_ne_v0 p, ite_false]; split_ifs <;> push_cast <;> constructor <;> linarith
  have he : ∀ e : Fin 24, 0 ≤ yHalf (liuEdgeEven e) + yHalf (liuEdgeOdd e) + (liuEdgeGamma e : ℝ) := fun e => by
    have hg : (0 : ℝ) ≤ (liuEdgeGamma e : ℝ) := by dsimp only [liuEdgeGamma]; split_ifs <;> norm_num
    dsimp only [yHalf]; simp only [liu_even_edges_ne_v0 e, ite_false]; split_ifs <;> linarith
  obtain ⟨_, hedge, hcube⟩ := mkUnifLiu_props L yHalf hy0 hz hw he
  refine ⟨(liuBipartiteSpec L).projFull (mkUnifLiu L yHalf), fun i => ?_⟩
  have hi := (finSumFinEquiv.apply_symm_apply i).symm
  rw [hi]
  rcases finSumFinEquiv.symm i with e | k
  · have hg : (0 : ℝ) ≤ (liuEdgeGamma e : ℝ) := by dsimp only [liuEdgeGamma]; split_ifs <;> norm_num
    have hs := hedge e
    have hpos : 0 < yHalf (liuEdgeEven e) + yHalf (liuEdgeOdd e) + (liuEdgeGamma e : ℝ) := by
      dsimp only [yHalf]; simp only [liu_even_edges_ne_v0 e, ite_false]; split_ifs <;> linarith
    linarith
  · exact sub_pos.mp (hcube k)

/-- Integer potential witnessing irredundancy & single-tightness of edge facet `e₀` for `L ≥ 2`. -/
def liuYEdge_int (e₀ : Fin 24) (w : Fin 12) : ℤ :=
  if w = liuV0 then 0
  else if w = liuEdgeEven e₀ then (if liuEdgeOdd e₀ = liuV0 then -liuEdgeGamma e₀ else 1)
  else if w = liuEdgeOdd e₀ then -liuEdgeGamma e₀ - 1
  else 3

lemma liuYEdge_v0 : ∀ e₀ : Fin 24, liuYEdge_int e₀ liuV0 = 0 := by decide
lemma liuYEdge_bounds : ∀ e₀ : Fin 24, ∀ w : Fin 12, -2 ≤ liuYEdge_int e₀ w ∧ liuYEdge_int e₀ w ≤ 3 := by decide
lemma liuYEdge_opp_bounds : ∀ e₀ : Fin 24, ∀ p : Fin 12,
    1 ≤ liuYEdge_int e₀ (liuOppEven p) + liuYEdge_int e₀ (liuOppOdd p) ∧
      liuYEdge_int e₀ (liuOppEven p) + liuYEdge_int e₀ (liuOppOdd p) ≤ 6 := by decide
lemma liuYEdge_edge_slack : ∀ e₀ e : Fin 24,
    (if e = e₀ then liuYEdge_int e₀ (liuEdgeEven e) + liuYEdge_int e₀ (liuEdgeOdd e) + liuEdgeGamma e = 0
     else 1 ≤ liuYEdge_int e₀ (liuEdgeEven e) + liuYEdge_int e₀ (liuEdgeOdd e) + liuEdgeGamma e) := by decide

/-- Every edge row `finSumFinEquiv (Sum.inl e₀)` of `Q_{01}^{full}(L)` has a single-tight witness for `L ≥ 2`. -/
theorem liuFullDim_edge_single_tight (L : ℕ) (hL : 2 ≤ L) (e₀ : Fin 24) :
    HasSingleTightWitness ((liuBipartiteSpec L).fullDimRep (liu_binVerts_nonempty L))
      (finSumFinEquiv (Sum.inl e₀)) := by
  let yE : Fin 12 → ℝ := fun w => (liuYEdge_int e₀ w : ℝ)
  have hy0 : yE liuV0 = 0 := by simp [yE, liuYEdge_v0 e₀]
  have hz : ∀ u : Fin 11, 0 < yE (freeToNode u) + ((L : ℝ) + 2) ∧
      yE (freeToNode u) + ((L : ℝ) + 2) < ((2 * L + 4 : ℕ) : ℝ) := fun u => by
    have hb := liuYEdge_bounds e₀ (freeToNode u)
    have hL_r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hb1 : (-2 : ℝ) ≤ yE (freeToNode u) := by dsimp only [yE]; exact_mod_cast hb.1
    have hb2 : yE (freeToNode u) ≤ (3 : ℝ) := by dsimp only [yE]; exact_mod_cast hb.2
    push_cast; constructor <;> linarith
  have hw : ∀ p : Fin 12, 0 < yE (liuOppEven p) + yE (liuOppOdd p) ∧
      yE (liuOppEven p) + yE (liuOppOdd p) < ((2 * L + 6 : ℕ) : ℝ) := fun p => by
    have hb := liuYEdge_opp_bounds e₀ p
    have hL_r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hb1 : (1 : ℝ) ≤ yE (liuOppEven p) + yE (liuOppOdd p) := by dsimp only [yE]; exact_mod_cast hb.1
    have hb2 : yE (liuOppEven p) + yE (liuOppOdd p) ≤ (6 : ℝ) := by dsimp only [yE]; exact_mod_cast hb.2
    push_cast; constructor <;> linarith
  have he : ∀ e : Fin 24, 0 ≤ yE (liuEdgeEven e) + yE (liuEdgeOdd e) + (liuEdgeGamma e : ℝ) := fun e => by
    have hsl := liuYEdge_edge_slack e₀ e
    by_cases hee : e = e₀
    · subst hee; simp only [ite_true] at hsl
      dsimp only [yE]; exact_mod_cast hsl.ge
    · simp only [hee, ite_false] at hsl
      have hr : (1 : ℝ) ≤ yE (liuEdgeEven e) + yE (liuEdgeOdd e) + (liuEdgeGamma e : ℝ) := by
        dsimp only [yE]; exact_mod_cast hsl
      linarith
  obtain ⟨hmem, hedge, hcube⟩ := mkUnifLiu_props L yE hy0 hz hw he
  refine ⟨(liuBipartiteSpec L).projFull (mkUnifLiu L yE), hmem, ?_, ?_⟩
  · rw [hedge e₀]
    have hsl := liuYEdge_edge_slack e₀ e₀
    simp only [ite_true] at hsl
    dsimp only [yE]; exact_mod_cast hsl
  · intro i' hne'
    have hi' := (finSumFinEquiv.apply_symm_apply i').symm
    rw [hi']
    rcases hi's : finSumFinEquiv.symm i' with e | k
    · rw [hedge e]
      have hee : e ≠ e₀ := fun heq => hne' (by apply finSumFinEquiv.symm.injective; rw [hi's, heq, Equiv.symm_apply_apply])
      have hsl := liuYEdge_edge_slack e₀ e
      simp only [hee, ite_false] at hsl
      have hr : (1 : ℝ) ≤ yE (liuEdgeEven e) + yE (liuEdgeOdd e) + (liuEdgeGamma e : ℝ) := by
        dsimp only [yE]; exact_mod_cast hsl
      linarith
    · exact hcube k

end LiuFacetWitnessesSection

end Phase6Mathlib.ZeroOneXC
