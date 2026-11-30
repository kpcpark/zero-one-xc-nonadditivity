import ZeroOneXCNonadditivity.BTULiuGraph

/-!
# Liu Sharpened `ℓ₁` Lower Bounds (`d ∈ {1, 2}`) and Exact Ranks of `M_{01}(L)` (`L ≥ 8000`)

This module proves:
1. Equivalence of `liuSBlock 1 L` with `liuSMatrix L` and `liuSBlock 2 L` with `liuSMatrix L ⊗_1 liuSMatrix L`.
2. Rational parameter bounds for `τ = 1/210`, `β = 1/38`, and ALL `L ≥ 8000`.
3. Unified sharpened `ℓ₁`-Proposition 9 (`prop9_liuSBlock_lb`): for `d ∈ {1, 2}` and `L ≥ 8000`,
   `nonnegRank (liuSBlock d L) ≥ 13 * d + 1` (including the `d = 2` Claim 3 block split).
4. **Theorem A2 (`theorem_A2_liu_M01_exact_ranks`)**: for ALL `L ≥ 8000`,
   `nonnegRank (liuEdgeSlack L) = 14` and `nonnegRank (liuEdgeSlack L ⊗_1 liuEdgeSlack L) = 27`.
-/

noncomputable section

open scoped BigOperators

namespace Phase6Mathlib.ZeroOneXC

section BlockMatrixAndAnchorsSection

/-- Block-unified matrix `S^{(d)}(L)` indexed by `(Fin d × Fin 24) × (Fin d → Fin 3 × Option (Fin 12))`. -/
def liuSBlock (d L : ℕ) : Matrix (Fin d × Fin 24) (Fin d → Fin 3 × Option (Fin 12)) ℝ :=
  fun r q => liuSMatrix L r.2 (q r.1)

lemma liuSMatrix_nonneg (L : ℕ) (e : Fin 24) (q : Fin 3 × Option (Fin 12)) :
    0 ≤ liuSMatrix L e q := by
  dsimp only [liuSMatrix, liuX, liuR]
  have hx : 0 ≤ (liuX_int q.1 e : ℝ) := by rcases liu_X_int_01 q.1 e with h | h <;> simp [h]
  cases hq2 : q.2 with
  | none => simpa using hx
  | some u =>
    have hr : 0 ≤ (liuR_int e u : ℝ) := by rcases liu_R_int_01 e u with h | h <;> simp [h]
    exact add_nonneg hx (mul_nonneg (Nat.cast_nonneg L) hr)

lemma liuSBlock_nonneg (d L : ℕ) (r : Fin d × Fin 24) (q : Fin d → Fin 3 × Option (Fin 12)) :
    0 ≤ liuSBlock d L r q :=
  liuSMatrix_nonneg L r.2 (q r.1)

lemma liuX_le_one (t : Fin 3) (e : Fin 24) : liuX t e ≤ 1 := by
  dsimp only [liuX]; rcases liu_X_int_01 t e with h | h <;> simp [h]

lemma liuX_kill_real (e : Fin 24) : liuX (liuKillType e) e = 0 := by
  dsimp only [liuX]; simp [liu_X_killType_zero e]

lemma liuR_eq_zero_or_one (e : Fin 24) (v : Fin 12) : liuR e v = 0 ∨ liuR e v = 1 := by
  dsimp only [liuR]; rcases liu_R_int_01 e v with h | h <;> simp [h]

lemma liuR_eq_one_iff (e : Fin 24) (v : Fin 12) : liuR e v = 1 ↔ liuR_int e v = 1 := by
  dsimp only [liuR]; norm_cast

lemma liu_edge_unique_of_endpoints (e₁ e₂ : Fin 24) (v₁ v₂ : Fin 12) (hne : v₁ ≠ v₂)
    (h11 : liuR_int e₁ v₁ = 1) (h12 : liuR_int e₁ v₂ = 1)
    (h21 : liuR_int e₂ v₁ = 1) (h22 : liuR_int e₂ v₂ = 1) : e₁ = e₂ := by
  let S := Finset.univ.filter fun e : Fin 24 => liuR_int e v₁ = 1 ∧ liuR_int e v₂ = 1
  have h1 : e₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, h11, h12⟩
  have h2 : e₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e₂, h21, h22⟩
  exact Finset.card_le_one.mp (liu_edge_simple v₁ v₂ hne) e₁ h1 e₂ h2

lemma nonnegRank_liuSBlock_one (L : ℕ) :
    nonnegRank (liuSBlock 1 L) = nonnegRank (liuSMatrix L) := by
  let eR : Fin 24 ≃ Fin 1 × Fin 24 :=
    { toFun := fun e => (0, e)
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨a, _⟩ => by fin_cases a; rfl }
  let eC : (Fin 3 × Option (Fin 12)) ≃ (Fin 1 → Fin 3 × Option (Fin 12)) :=
    { toFun := fun q _ => q
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun a => by fin_cases a; rfl }
  have hsub : (liuSBlock 1 L).submatrix eR eC = liuSMatrix L := by
    ext e q; rfl
  rw [← hsub, nonnegRank_equiv_congr]

lemma nonnegRank_liuSBlock_two (L : ℕ) :
    nonnegRank (liuSBlock 2 L) = nonnegRank (oneProduct (liuSMatrix L) (liuSMatrix L)) := by
  let eR : Fin 24 ⊕ Fin 24 ≃ Fin 2 × Fin 24 :=
    { toFun := Sum.elim (fun e => (0, e)) (fun e => (1, e))
      invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      left_inv := fun r => by rcases r with e | e <;> simp
      right_inv := fun ⟨a, _⟩ => by fin_cases a <;> rfl }
  let eC : ((Fin 3 × Option (Fin 12)) × (Fin 3 × Option (Fin 12))) ≃
      (Fin 2 → Fin 3 × Option (Fin 12)) :=
    { toFun := fun q i => if i = 0 then q.1 else q.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => funext fun i => by fin_cases i <;> rfl }
  have hsub : (liuSBlock 2 L).submatrix eR eC = oneProduct (liuSMatrix L) (liuSMatrix L) := by
    ext r q; rcases r with e₁ | e₂ <;> rfl
  rw [← hsub, nonnegRank_equiv_congr]

/-- Real signed alternating sum along `6`-cycle `c`. -/
def liuCycAlt (c : Fin 6 → Bool) (f : Fin 24 → ℝ) : ℝ :=
  ∑ j : Fin 6, (liuCycSign j : ℝ) * f (liuCycEdge c j)

lemma liuCycAlt_sum {κ : Type*} (s : Finset κ) (c : Fin 6 → Bool) (f : κ → Fin 24 → ℝ) :
    liuCycAlt c (fun e => ∑ k ∈ s, f k e) = ∑ k ∈ s, liuCycAlt c (f k) := by
  dsimp only [liuCycAlt]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma liuCycAlt_smul (c : Fin 6 → Bool) (a : ℝ) (f : Fin 24 → ℝ) :
    liuCycAlt c (fun e => a * f e) = a * liuCycAlt c f := by
  dsimp only [liuCycAlt]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma liuCycAlt_add (c : Fin 6 → Bool) (f g : Fin 24 → ℝ) :
    liuCycAlt c (fun e => f e + g e) = liuCycAlt c f + liuCycAlt c g := by
  dsimp only [liuCycAlt]
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma liuCycAlt_X_eq_one (c : Fin 6 → Bool) (t : Fin 3) :
    liuCycAlt c (fun e => liuX t e) = 1 := by
  dsimp only [liuCycAlt, liuX]
  exact_mod_cast liu_cyc_sum_X_one c t

lemma liuCycAlt_R_eq_zero (c : Fin 6 → Bool) (v : Fin 12) :
    liuCycAlt c (fun e => liuR e v) = 0 := by
  dsimp only [liuCycAlt, liuR]
  exact_mod_cast liu_cyc_sum_R_zero c v

private lemma liuCycAlt_split (c : Fin 6 → Bool) (f : Fin 24 → ℝ) :
    liuCycAlt c f =
      (∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0), f (liuCycEdge c j)) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0), f (liuCycEdge c j)) := by
  dsimp only [liuCycAlt]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 6 => j.val % 2 = 0)]
  have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0),
      (liuCycSign j : ℝ) * f (liuCycEdge c j)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0), f (liuCycEdge c j) :=
    Finset.sum_congr rfl fun j hj => by
      simp [liuCycSign, (Finset.mem_filter.mp hj).2]
  have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 => ¬(j.val % 2 = 0)),
      (liuCycSign j : ℝ) * f (liuCycEdge c j)) =
      -(∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0), f (liuCycEdge c j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [liuCycSign, (Finset.mem_filter.mp hj).2]
  rw [h1, h2]; ring

lemma liuCycAlt_abs_le_3 (c : Fin 6 → Bool) (f : Fin 24 → ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ j : Fin 6, 0 ≤ f (liuCycEdge c j) ∧ f (liuCycEdge c j) ≤ M) :
    |liuCycAlt c f| ≤ 3 * M := by
  rw [liuCycAlt_split c f]
  have hce : (Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0)).card = 3 := by decide
  have hco : (Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0)).card = 3 := by decide
  have he0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0), f (liuCycEdge c j) :=
    Finset.sum_nonneg fun j _ => (hf j).1
  have ho0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0), f (liuCycEdge c j) :=
    Finset.sum_nonneg fun j _ => (hf j).1
  have he3 : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0), f (liuCycEdge c j)) ≤ 3 * M := by
    calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0), M :=
          Finset.sum_le_sum fun j _ => (hf j).2
      _ = 3 * M := by rw [Finset.sum_const, hce, nsmul_eq_mul]; ring
  have ho3 : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0), f (liuCycEdge c j)) ≤ 3 * M := by
    calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0), M :=
          Finset.sum_le_sum fun j _ => (hf j).2
      _ = 3 * M := by rw [Finset.sum_const, hco, nsmul_eq_mul]; ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma liuCycAlt_abs_R_perturb (c : Fin 6 → Bool) (v : Fin 12) (y : Fin 24 → ℝ) {α₀ ρ₀ : ℝ}
    (hα : 0 ≤ α₀) (_hρ : 0 ≤ ρ₀)
    (hbd : ∀ j : Fin 6,
      -(α₀ * liuR (liuCycEdge c j) v) ≤ y (liuCycEdge c j) - liuR (liuCycEdge c j) v ∧
      y (liuCycEdge c j) - liuR (liuCycEdge c j) v ≤ ρ₀) :
    |liuCycAlt c y| ≤ α₀ + 3 * ρ₀ := by
  let δ : Fin 24 → ℝ := fun e => y e - liuR e v
  have hdec : liuCycAlt c y = liuCycAlt c (fun e => liuR e v) + liuCycAlt c δ := by
    rw [← liuCycAlt_add]; refine Finset.sum_congr rfl fun j _ => by dsimp only [δ]; ring
  rw [hdec, liuCycAlt_R_eq_zero, zero_add, liuCycAlt_split c δ]
  have hce : (Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0)).card = 3 := by decide
  have hco : (Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0)).card = 3 := by decide
  have hinc := liu_cyc_inc_at_node c v
  have hr_sum : ∀ (S : Finset (Fin 6)) (_ : (S.filter fun j => liuR_int (liuCycEdge c j) v = 1).card ≤ 1),
      (∑ j ∈ S, liuR (liuCycEdge c j) v) ≤ 1 := fun S hcard => by
    have hsplit : (∑ j ∈ S, liuR (liuCycEdge c j) v) =
        ∑ j ∈ S.filter (fun j => liuR_int (liuCycEdge c j) v = 1), (1 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun j => liuR_int (liuCycEdge c j) v = 1)]
      have h0 : (∑ j ∈ S.filter (fun j => ¬(liuR_int (liuCycEdge c j) v = 1)),
          liuR (liuCycEdge c j) v) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hne := (Finset.mem_filter.mp hj).2
          rcases liu_R_int_01 (liuCycEdge c j) v with h0 | h1
          · simp [liuR, h0]
          · exact False.elim (hne h1)
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun j hj => by simp [liuR, (Finset.mem_filter.mp hj).2]
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  have hsum_even_lo : -α₀ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0), δ (liuCycEdge c j) := by
    have h1 : -(α₀ * ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0), liuR (liuCycEdge c j) v) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0), δ (liuCycEdge c j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => (hbd j).1
    have hcard : ((Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0)).filter
        (fun j => liuR_int (liuCycEdge c j) v = 1)).card ≤ 1 := by
      convert hinc.1 using 2; ext j; simp
    have hle1 := hr_sum _ hcard
    nlinarith
  have hsum_odd_lo : -α₀ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0), δ (liuCycEdge c j) := by
    have h1 : -(α₀ * ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0), liuR (liuCycEdge c j) v) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0), δ (liuCycEdge c j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => (hbd j).1
    have hcard : ((Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0)).filter
        (fun j => liuR_int (liuCycEdge c j) v = 1)).card ≤ 1 := by
      convert hinc.2 using 2; ext j; simp
    have hle1 := hr_sum _ hcard
    nlinarith
  have hsum_even_hi : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0), δ (liuCycEdge c j)) ≤ 3 * ρ₀ := by
    calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 = 0), ρ₀ :=
          Finset.sum_le_sum fun j _ => (hbd j).2
      _ = 3 * ρ₀ := by rw [Finset.sum_const, hce, nsmul_eq_mul]; ring
  have hsum_odd_hi : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0), δ (liuCycEdge c j)) ≤ 3 * ρ₀ := by
    calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin 6 => j.val % 2 ≠ 0), ρ₀ :=
          Finset.sum_le_sum fun j _ => (hbd j).2
      _ = 3 * ρ₀ := by rw [Finset.sum_const, hco, nsmul_eq_mul]; ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Rational threshold `1 / (L * τ) ≤ β` for `τ = 1/210`, `β = 1/38`, `L ≥ 8000`. -/
lemma liu_inv_lt_beta (L : ℕ) (hL : 8000 ≤ L) :
    1 / ((L : ℝ) * (1 / 210 : ℝ)) ≤ (1 / 38 : ℝ) := by
  have hLr : (8000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hinv : (1 : ℝ) / (L : ℝ) ≤ 1 / 8000 := one_div_le_one_div_of_le (by norm_num) hLr
  rw [show (1 : ℝ) / ((L : ℝ) * (1 / 210 : ℝ)) = 210 * (1 / (L : ℝ)) by ring]
  linarith

/-- Claim 2 rational threshold `c_2 < 1` for `L ≥ 8000`, `τ = 1/210`, `β = 1/38`. -/
lemma liu_c2_lt_one (L : ℕ) (hL : 8000 ≤ L) :
    4 * (1 + 1 / (L : ℝ)) * (1 / 38 : ℝ) + 26 * (1 / 210 : ℝ) < 1 := by
  have hLr : (8000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hinv : (1 : ℝ) / (L : ℝ) ≤ 1 / 8000 := one_div_le_one_div_of_le (by norm_num) hLr
  linarith

/-- Claim 3 rational threshold `c_3 < 1` for `L ≥ 8000`, `τ = 1/210`, `β = 1/38`. -/
lemma liu_c3_lt_one (L : ℕ) (hL : 8000 ≤ L) :
    18 * (1 / 38 : ℝ) + 3 * (1 + 1 / (L : ℝ)) *
      (25 * (1 / 210 : ℝ) + 6 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ)) ^ 2 < 1 := by
  have hLr : (8000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hinv : (1 : ℝ) / (L : ℝ) ≤ 1 / 8000 := one_div_le_one_div_of_le (by norm_num) hLr
  have hinv0 : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  have h1 : (1 + 1 / (L : ℝ)) * (25 * (1 / 210 : ℝ) + 6 * (1 / (L : ℝ))) ≤
      (1 + 1 / 8000 : ℝ) * (25 * (1 / 210 : ℝ) + 6 * (1 / 8000 : ℝ)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  rw [show 6 / (L : ℝ) = 6 * (1 / (L : ℝ)) by ring]
  have hden : (0 : ℝ) < (1 - 25 * (1 / 210 : ℝ)) ^ 2 := by norm_num
  have hmul : 3 * (1 + 1 / (L : ℝ)) * (25 * (1 / 210 : ℝ) + 6 * (1 / (L : ℝ))) /
      (1 - 25 * (1 / 210 : ℝ)) ^ 2 ≤
      3 * ((1 + 1 / 8000 : ℝ) * (25 * (1 / 210 : ℝ) + 6 * (1 / 8000 : ℝ))) /
      (1 - 25 * (1 / 210 : ℝ)) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  linarith

end BlockMatrixAndAnchorsSection

section Prop9AndTheoremA2Section

/-- Normalized minimal nonnegative factorization bundle of `liuSBlock d L`. -/
private structure LiuBlockFact (d L r : ℕ) where
  g : Fin r → Fin d × Fin 24 → ℝ
  coeff : Fin r → (Fin d → Fin 3 × Option (Fin 12)) → ℝ
  hg01 : ∀ k row, 0 ≤ g k row ∧ g k row ≤ 1
  hcoeff0 : ∀ k col, 0 ≤ coeff k col
  hdecomp : ∀ row col, (∑ k : Fin r, g k row * coeff k col) = liuSBlock d L row col
  hpeak : ∀ k, ∃ row, g k row = 1

private noncomputable def ofMinimalLiuFact {d L : ℕ} (hd : 1 ≤ d)
    (F : NonnegFact (liuSBlock d L) (nonnegRank (liuSBlock d L)))
    (hmin : ∀ k, (∃ row, 0 < F.U k row) ∧ (∃ col, 0 < F.V k col)) :
    LiuBlockFact d L (nonnegRank (liuSBlock d L)) :=
  let hne : (Finset.univ : Finset (Fin d × Fin 24)).Nonempty := ⟨(⟨0, hd⟩, 0), Finset.mem_univ _⟩
  let M : Fin _ → ℝ := fun k => Finset.univ.sup' hne (fun row => F.U k row)
  have hMpos : ∀ k, 0 < M k := fun k => by
    obtain ⟨row₀, hpos⟩ := (hmin k).1
    exact lt_of_lt_of_le hpos (Finset.le_sup' (fun r => F.U k r) (Finset.mem_univ row₀))
  { g := fun k row => F.U k row / M k
    coeff := fun k col => M k * F.V k col
    hg01 := fun k row =>
      ⟨div_nonneg (F.U_nonneg k row) (hMpos k).le,
       (div_le_one (hMpos k)).mpr (Finset.le_sup' (fun r => F.U k r) (Finset.mem_univ row))⟩
    hcoeff0 := fun k col => mul_nonneg (hMpos k).le (F.V_nonneg k col)
    hdecomp := fun row col => by
      have hterm : ∀ k, (F.U k row / M k) * (M k * F.V k col) = F.U k row * F.V k col :=
        fun k => by field_simp [(hMpos k).ne']
      simp_rw [hterm]
      exact F.decomp row col
    hpeak := fun k => by
      obtain ⟨rowPk, _, heq⟩ := Finset.exists_mem_eq_sup' hne (fun row => F.U k row)
      refine ⟨rowPk, ?_⟩
      rw [← heq]
      exact div_self (hMpos k).ne' }

private def liuLam {d L r : ℕ} (F : LiuBlockFact d L r) (b : Fin d) (v : Fin 12) (k : Fin r) : ℝ :=
  F.coeff k (fun b' => if b' = b then (0, some v) else (0, none)) / (L : ℝ)

private def liuMu {d L r : ℕ} (F : LiuBlockFact d L r) (t_fn : Fin d → Fin 3) (k : Fin r) : ℝ :=
  F.coeff k (fun b => (t_fn b, none))

private lemma liuLam_nonneg {d L r : ℕ} (F : LiuBlockFact d L r) (b : Fin d) (v : Fin 12) (k : Fin r) :
    0 ≤ liuLam F b v k :=
  div_nonneg (F.hcoeff0 k _) (Nat.cast_nonneg L)

private lemma liuMu_nonneg {d L r : ℕ} (F : LiuBlockFact d L r) (t_fn : Fin d → Fin 3) (k : Fin r) :
    0 ≤ liuMu F t_fn k :=
  F.hcoeff0 k _

private lemma liuLam_eval {d L r : ℕ} (hL : 0 < L) (F : LiuBlockFact d L r)
    (b : Fin d) (v : Fin 12) (b' : Fin d) (e : Fin 24) :
    (∑ k : Fin r, liuLam F b v k * F.g k (b', e)) =
      (if b' = b then liuR e v else 0) + liuX 0 e / (L : ℝ) := by
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hdec := F.hdecomp (b', e) (fun b'' => if b'' = b then (0, some v) else (0, none))
  dsimp only [liuSBlock, liuSMatrix] at hdec
  have hsum : (∑ k : Fin r, liuLam F b v k * F.g k (b', e)) =
      (∑ k : Fin r, F.g k (b', e) * F.coeff k (fun b'' => if b'' = b then (0, some v) else (0, none))) /
        (L : ℝ) := by
    simp only [liuLam, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, hdec]
  by_cases hbb : b' = b
  · simp only [hbb, ite_true]
    field_simp [hLp.ne']; ring
  · simp only [hbb, ite_false, add_zero]
    field_simp [hLp.ne']; ring

private lemma liuMu_eval {d L r : ℕ} (F : LiuBlockFact d L r)
    (t_fn : Fin d → Fin 3) (b' : Fin d) (e : Fin 24) :
    (∑ k : Fin r, liuMu F t_fn k * F.g k (b', e)) = liuX (t_fn b') e := by
  have hdec := F.hdecomp (b', e) (fun b => (t_fn b, none))
  dsimp only [liuSBlock, liuSMatrix] at hdec
  simp only [add_zero] at hdec
  calc (∑ k : Fin r, liuMu F t_fn k * F.g k (b', e))
      = ∑ k : Fin r, F.g k (b', e) * F.coeff k (fun b => (t_fn b, none)) :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = liuX (t_fn b') e := hdec

private lemma liuMu_le_one_of_peak {d L r : ℕ} (F : LiuBlockFact d L r)
    (t_fn : Fin d → Fin 3) (k : Fin r) : liuMu F t_fn k ≤ 1 := by
  obtain ⟨⟨b, e⟩, hpk⟩ := F.hpeak k
  have hle : liuMu F t_fn k * F.g k (b, e) ≤ ∑ j : Fin r, liuMu F t_fn j * F.g j (b, e) :=
    Finset.single_le_sum (fun j _ => mul_nonneg (liuMu_nonneg F t_fn j) (F.hg01 j (b, e)).1)
      (Finset.mem_univ k)
  rw [hpk, mul_one, liuMu_eval] at hle
  exact hle.trans (liuX_le_one _ _)

private lemma liuMu_zero_of_kill {d L r : ℕ} (F : LiuBlockFact d L r)
    (t_fn : Fin d → Fin 3) {k : Fin r} {b : Fin d} {e : Fin 24}
    (hge : (0 : ℝ) < F.g k (b, e)) (ht : t_fn b = liuKillType e) :
    liuMu F t_fn k = 0 := by
  have hle : liuMu F t_fn k * F.g k (b, e) ≤ ∑ j : Fin r, liuMu F t_fn j * F.g j (b, e) :=
    Finset.single_le_sum (fun j _ => mul_nonneg (liuMu_nonneg F t_fn j) (F.hg01 j (b, e)).1)
      (Finset.mem_univ k)
  rw [liuMu_eval, ht, liuX_kill_real] at hle
  have h0 : liuMu F t_fn k * F.g k (b, e) = 0 :=
    le_antisymm hle (mul_nonneg (liuMu_nonneg F t_fn k) hge.le)
  exact (mul_eq_zero.mp h0).resolve_right hge.ne'

private def liuActive {d L r : ℕ} (F : LiuBlockFact d L r) (k : Fin r) (p : Fin d × Fin 12) : Prop :=
  (1 / 210 : ℝ) ≤ liuLam F p.1 p.2 k

private def liuShared {d L r : ℕ} (F : LiuBlockFact d L r) (k : Fin r) : Prop :=
  ∃ p₁ p₂ : Fin d × Fin 12, p₁ ≠ p₂ ∧ liuActive F k p₁ ∧ liuActive F k p₂

private def liuPrivate {d L r : ℕ} (F : LiuBlockFact d L r) (k : Fin r) (p : Fin d × Fin 12) : Prop :=
  liuActive F k p ∧ ∀ p', liuActive F k p' → p' = p

private lemma liuClaim1_off_support {d L r : ℕ} (hL : 8000 ≤ L) (F : LiuBlockFact d L r)
    {k : Fin r} {b : Fin d} {v : Fin 12} (hact : liuActive F k (b, v))
    {b' : Fin d} {e : Fin 24} (hoff : b' ≠ b ∨ liuR e v = 0) :
    F.g k (b', e) ≤ (1 / 38 : ℝ) := by
  have hLpos : 0 < L := by omega
  have hsingle : liuLam F b v k * F.g k (b', e) ≤ ∑ j : Fin r, liuLam F b v j * F.g j (b', e) :=
    Finset.single_le_sum (fun j _ => mul_nonneg (liuLam_nonneg F b v j) (F.hg01 j (b', e)).1)
      (Finset.mem_univ k)
  rw [liuLam_eval hLpos F b v b' e] at hsingle
  have hzero : (if b' = b then liuR e v else 0) = 0 := by
    rcases hoff with hne | h0
    · simp [hne]
    · split_ifs <;> simp [h0]
  rw [hzero, zero_add] at hsingle
  have hnum : liuX 0 e / (L : ℝ) ≤ 1 / (L : ℝ) :=
    div_le_div_of_nonneg_right (liuX_le_one 0 e) (Nat.cast_nonneg L)
  have hmul : (1 / 210 : ℝ) * F.g k (b', e) ≤ 1 / (L : ℝ) :=
    (mul_le_mul_of_nonneg_right hact (F.hg01 k (b', e)).1).trans (hsingle.trans hnum)
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hdiv : F.g k (b', e) ≤ 1 / ((L : ℝ) * (1 / 210 : ℝ)) := by
    have h1 : F.g k (b', e) ≤ (1 / (L : ℝ)) / (1 / 210 : ℝ) :=
      (le_div_iff₀ (by norm_num)).mpr (by linarith)
    rwa [div_div] at h1
  exact hdiv.trans (liu_inv_lt_beta L hL)

private lemma liuClaim1_has_peak_on_star {d L r : ℕ} (hL : 8000 ≤ L) (F : LiuBlockFact d L r)
    {k : Fin r} {b : Fin d} {v : Fin 12} (hact : liuActive F k (b, v)) :
    ∃ e : Fin 24, F.g k (b, e) = 1 ∧ liuR e v = 1 := by
  obtain ⟨⟨b', e'⟩, hpk⟩ := F.hpeak k
  have hbb' : b' = b := by
    by_contra hne
    have hle := liuClaim1_off_support hL F hact (b' := b') (e := e') (Or.inl hne)
    rw [hpk] at hle; norm_num at hle
  subst hbb'
  have hr1 : liuR e' v = 1 := by
    rcases liuR_eq_zero_or_one e' v with h0 | h1
    · have hle := liuClaim1_off_support hL F hact (b' := b') (e := e') (Or.inr h0)
      rw [hpk] at hle; norm_num at hle
    · exact h1
  exact ⟨e', hpk, hr1⟩

private lemma liuClaim1_shared_unique_peak {d L r : ℕ} (hL : 8000 ≤ L) (F : LiuBlockFact d L r)
    {k : Fin r} (hsh : liuShared F k) :
    ∃ (bPk : Fin d) (ePk : Fin 24),
      F.g k (bPk, ePk) = 1 ∧ (∀ p, p ≠ (bPk, ePk) → F.g k p ≤ (1 / 38 : ℝ)) ∧
      (∀ b v, liuActive F k (b, v) → b = bPk ∧ liuR_int ePk v = 1) := by
  obtain ⟨⟨b₁, v₁⟩, ⟨b₂, v₂⟩, hne, hact1, hact2⟩ := hsh
  obtain ⟨e₁, hpk1, hr11⟩ := liuClaim1_has_peak_on_star hL F hact1
  obtain ⟨e₂, hpk2, hr22⟩ := liuClaim1_has_peak_on_star hL F hact2
  have hb12 : b₁ = b₂ := by
    by_contra hne_b
    have hle := liuClaim1_off_support hL F hact1 (b' := b₂) (e := e₂) (Or.inl (Ne.symm hne_b))
    rw [hpk2] at hle; norm_num at hle
  subst hb12
  have hv12 : v₁ ≠ v₂ := fun hv => hne (by subst hv; rfl)
  have hr1_at_v2 : liuR e₁ v₂ = 1 := by
    rcases liuR_eq_zero_or_one e₁ v₂ with h0 | h1
    · have hle := liuClaim1_off_support hL F hact2 (b' := b₁) (e := e₁) (Or.inr h0)
      rw [hpk1] at hle; norm_num at hle
    · exact h1
  have hr2_at_v1 : liuR e₂ v₁ = 1 := by
    rcases liuR_eq_zero_or_one e₂ v₁ with h0 | h1
    · have hle := liuClaim1_off_support hL F hact1 (b' := b₁) (e := e₂) (Or.inr h0)
      rw [hpk2] at hle; norm_num at hle
    · exact h1
  have he12 : e₁ = e₂ :=
    liu_edge_unique_of_endpoints e₁ e₂ v₁ v₂ hv12
      ((liuR_eq_one_iff _ _).mp hr11) ((liuR_eq_one_iff _ _).mp hr1_at_v2)
      ((liuR_eq_one_iff _ _).mp hr2_at_v1) ((liuR_eq_one_iff _ _).mp hr22)
  refine ⟨b₁, e₁, hpk1, fun ⟨b', e'⟩ hpe => ?_, fun b v hactv => ?_⟩
  · by_cases hbb : b' = b₁
    · rw [hbb]
      have hee : e' ≠ e₁ := fun he => hpe (by subst he; rw [hbb])
      have hv_or : liuR e' v₁ = 0 ∨ liuR e' v₂ = 0 := by
        by_contra hboth
        have h1 : liuR e' v₁ = 1 := (liuR_eq_zero_or_one e' v₁).resolve_left (fun h => hboth (Or.inl h))
        have h2 : liuR e' v₂ = 1 := (liuR_eq_zero_or_one e' v₂).resolve_left (fun h => hboth (Or.inr h))
        exact hee (liu_edge_unique_of_endpoints e' e₁ v₁ v₂ hv12
          ((liuR_eq_one_iff _ _).mp h1) ((liuR_eq_one_iff _ _).mp h2)
          ((liuR_eq_one_iff _ _).mp hr11) ((liuR_eq_one_iff _ _).mp hr1_at_v2))
      rcases hv_or with h0 | h0
      · exact liuClaim1_off_support hL F hact1 (b' := b₁) (e := e') (Or.inr h0)
      · exact liuClaim1_off_support hL F hact2 (b' := b₁) (e := e') (Or.inr h0)
    · exact liuClaim1_off_support hL F hact1 (b' := b') (e := e') (Or.inl hbb)
  · have hb : b = b₁ := by
      by_contra hneb
      have hle := liuClaim1_off_support hL F hactv (b' := b₁) (e := e₁) (Or.inl (Ne.symm hneb))
      rw [hpk1] at hle; norm_num at hle
    have hre : liuR_int e₁ v = 1 := by
      rcases liu_R_int_01 e₁ v with h0 | h1
      · have hle := liuClaim1_off_support hL F hactv (b' := b₁) (e := e₁) (Or.inr (by simp [liuR, h0]))
        rw [hpk1] at hle; norm_num at hle
      · exact h1
    exact ⟨hb, hre⟩

private lemma liuClaim2_exists_priv_inj {d L r : ℕ} (hd2 : d ≤ 2) (hL : 8000 ≤ L)
    (hr : r ≤ 13 * d) (F : LiuBlockFact d L r) :
    ∃ priv : Fin d × Fin 12 ↪ Fin r, ∀ p, liuPrivate F (priv p) p := by
  classical
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  by_contra hno
  have hex_miss : ∃ p₀ : Fin d × Fin 12, ∀ k : Fin r, ¬ liuPrivate F k p₀ := by
    by_contra hall; push Not at hall
    choose priv hpriv using hall
    have hinj : Function.Injective priv := fun p₁ p₂ heq => by
      have hp1 := hpriv p₁; rw [heq] at hp1
      exact (hpriv p₂).2 p₁ hp1.1
    exact hno ⟨⟨priv, hinj⟩, hpriv⟩
  obtain ⟨⟨b₀, v₀⟩, hmiss⟩ := hex_miss
  let S_of : Fin d → Finset (Fin 12) := fun b =>
    Finset.univ.filter fun v => ∀ k : Fin r, ¬ liuPrivate F k (b, v)
  have hS0_ne : (S_of b₀).Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hmiss⟩⟩
  have hSh_block_lb : ∀ b : Fin d,
      (if (S_of b).Nonempty then (S_of b).card + 3 else 0) ≤
        (Finset.univ.filter fun k : Fin r => liuShared F k ∧ ∃ e : Fin 24, F.g k (b, e) = 1).card := by
    intro b
    split_ifs with hSb_ne
    · let S := S_of b
      let E_cover := Finset.univ.filter fun e : Fin 24 => liuEdgeEven e ∈ S ∨ liuEdgeOdd e ∈ S
      have hcover_lb := liuG_edge_cover_lb S hSb_ne
      let F_shared : Finset (Fin 24) := E_cover.filter fun e =>
        ∃ k : Fin r, liuShared F k ∧ F.g k (b, e) = 1
      have hE_eq_F : E_cover = F_shared := by
        refine Finset.Subset.antisymm (fun e he => Finset.mem_filter.mpr ⟨he, ?_⟩)
          (Finset.filter_subset _ _)
        obtain ⟨v, hvS, hv_inc⟩ : ∃ v ∈ S, liuR_int e v = 1 := by
          rcases (Finset.mem_filter.mp he).2 with hve | hvo
          · exact ⟨liuEdgeEven e, hve, (liu_edge_endpoints_in_R e _).mpr (Or.inl rfl)⟩
          · exact ⟨liuEdgeOdd e, hvo, (liu_edge_endpoints_in_R e _).mpr (Or.inr rfl)⟩
        have hv_miss : ∀ k : Fin r, ¬ liuPrivate F k (b, v) := (Finset.mem_filter.mp hvS).2
        by_contra hnone; push Not at hnone
        let Ass : Finset (Fin r) := Finset.univ.filter fun k => liuActive F k (b, v)
        have hAss_all_sh : ∀ k ∈ Ass, liuShared F k := fun k hk => by
          have hact : liuActive F k (b, v) := (Finset.mem_filter.mp hk).2
          by_contra hnot_sh
          exact hv_miss k ⟨hact, fun p' hp' => by
            by_contra hne; exact hnot_sh ⟨p', (b, v), hne, hp', hact⟩⟩
        have hg_le_beta : ∀ k ∈ Ass, F.g k (b, e) ≤ (1 / 38 : ℝ) := fun k hk => by
          have hsh := hAss_all_sh k hk
          obtain ⟨bPk, ePk, hpk, hoff, _⟩ := liuClaim1_shared_unique_peak hL F hsh
          by_cases hsame : (b, e) = (bPk, ePk)
          · exfalso; rw [← hsame] at hpk; exact hnone k hsh hpk
          · exact hoff (b, e) hsame
        have hsum_ass : (∑ k ∈ Ass, liuLam F b v k) ≤ 4 * (1 + 1 / (L : ℝ)) := by
          let Est := Finset.univ.filter fun e' : Fin 24 => liuR_int e' v = 1
          have hEst_card : Est.card = 4 := liu_deg_four v
          have hk_peak_sum : ∀ k ∈ Ass, (1 : ℝ) ≤ ∑ e' ∈ Est, F.g k (b, e') := fun k hk => by
            obtain ⟨ePk, hpk, hr1⟩ := liuClaim1_has_peak_on_star hL F (Finset.mem_filter.mp hk).2
            have he_mem : ePk ∈ Est := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp only [liuR] at hr1; rcases liu_R_int_01 ePk v with h | h <;> simp_all⟩
            rw [← hpk]
            exact Finset.single_le_sum (fun e' _ => (F.hg01 k (b, e')).1) he_mem
          have hle1 : (∑ k ∈ Ass, liuLam F b v k) ≤
              ∑ k ∈ Ass, liuLam F b v k * ∑ e' ∈ Est, F.g k (b, e') :=
            Finset.sum_le_sum fun k hk =>
              le_mul_of_one_le_right (liuLam_nonneg F b v k) (hk_peak_sum k hk)
          have hle2 : (∑ k ∈ Ass, liuLam F b v k * ∑ e' ∈ Est, F.g k (b, e')) =
              ∑ e' ∈ Est, ∑ k ∈ Ass, liuLam F b v k * F.g k (b, e') := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
          have hle3 : (∑ e' ∈ Est, ∑ k ∈ Ass, liuLam F b v k * F.g k (b, e')) ≤
              ∑ e' ∈ Est, (1 + 1 / (L : ℝ)) :=
            Finset.sum_le_sum fun e' he' => by
              have hsub : (∑ k ∈ Ass, liuLam F b v k * F.g k (b, e')) ≤
                  ∑ k : Fin r, liuLam F b v k * F.g k (b, e') :=
                Finset.sum_le_univ_sum_of_nonneg fun k =>
                  mul_nonneg (liuLam_nonneg F b v k) (F.hg01 k (b, e')).1
              rw [liuLam_eval hLpos F b v b e'] at hsub
              simp only [ite_true] at hsub
              have hr_eq : liuR e' v = 1 := by simp [liuR, (Finset.mem_filter.mp he').2]
              have hxl := div_le_div_of_nonneg_right (liuX_le_one 0 e') hLr.le
              linarith
          rw [Finset.sum_const, hEst_card, nsmul_eq_mul] at hle3
          exact hle1.trans (hle2 ▸ hle3)
        have hsum_unass : (∑ k ∈ Finset.univ \ Ass, liuLam F b v k * F.g k (b, e)) ≤ 26 * (1 / 210 : ℝ) := by
          have hcard_le : (Finset.univ \ Ass).card ≤ 26 :=
            (Finset.card_le_card Finset.sdiff_subset).trans (by rw [Finset.card_univ, Fintype.card_fin]; omega)
          calc _ ≤ ∑ _ ∈ Finset.univ \ Ass, (1 / 210 : ℝ) := Finset.sum_le_sum fun k hk => by
                have hlt : liuLam F b v k < (1 / 210 : ℝ) := by
                  by_contra hge; apply (Finset.mem_sdiff.mp hk).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
                exact (mul_le_of_le_one_right (liuLam_nonneg F b v k) (F.hg01 k (b, e)).2).trans hlt.le
            _ = ((Finset.univ \ Ass).card : ℝ) * (1 / 210 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 26 * (1 / 210 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by norm_num)
        have hval1 : (1 : ℝ) ≤ ∑ k : Fin r, liuLam F b v k * F.g k (b, e) := by
          rw [liuLam_eval hLpos F b v b e]; simp only [ite_true]
          have hre : liuR e v = 1 := by simp [liuR, hv_inc]
          have hx0 : 0 ≤ liuX 0 e / (L : ℝ) := div_nonneg (by dsimp [liuX]; rcases liu_X_int_01 0 e with h | h <;> simp [h]) hLr.le
          linarith
        have hsplit : (∑ k : Fin r, liuLam F b v k * F.g k (b, e)) =
            (∑ k ∈ Ass, liuLam F b v k * F.g k (b, e)) +
            ∑ k ∈ Finset.univ \ Ass, liuLam F b v k * F.g k (b, e) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ Ass), add_comm]
        have hass_bd : (∑ k ∈ Ass, liuLam F b v k * F.g k (b, e)) ≤
            4 * (1 + 1 / (L : ℝ)) * (1 / 38 : ℝ) := by
          calc _ ≤ ∑ k ∈ Ass, liuLam F b v k * (1 / 38 : ℝ) :=
                Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hg_le_beta k hk) (liuLam_nonneg F b v k)
            _ = (∑ k ∈ Ass, liuLam F b v k) * (1 / 38 : ℝ) := (Finset.sum_mul _ _ _).symm
            _ ≤ 4 * (1 + 1 / (L : ℝ)) * (1 / 38 : ℝ) := mul_le_mul_of_nonneg_right hsum_ass (by norm_num)
        linarith [liu_c2_lt_one L hL]
      let Sh_b := Finset.univ.filter fun k : Fin r => liuShared F k ∧ ∃ e : Fin 24, F.g k (b, e) = 1
      have hSh_b_lb : F_shared.card ≤ Sh_b.card := by
        choose gSh hgSh using fun e (he : e ∈ F_shared) => (Finset.mem_filter.mp he).2
        have hsub : (F_shared.attach.image fun x : {e // e ∈ F_shared} => gSh x.1 x.2) ⊆ Sh_b := by
          intro k hk
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgSh x.1 x.2).1, x.1, (hgSh x.1 x.2).2⟩
        have hinj : Function.Injective (fun x : {e // e ∈ F_shared} => gSh x.1 x.2) := by
          intro x₁ x₂ heq
          obtain ⟨hsh1, hpk1⟩ := hgSh x₁.1 x₁.2
          obtain ⟨_, hpk2⟩ := hgSh x₂.1 x₂.2
          obtain ⟨bPk, ePk, _, hoff, _⟩ := liuClaim1_shared_unique_peak hL F hsh1
          have h1e : (b, x₁.1) = (bPk, ePk) := by
            by_contra hne; have := hoff (b, x₁.1) hne; rw [hpk1] at this; norm_num at this
          have h2e : (b, x₂.1) = (bPk, ePk) := by
            by_contra hne; have := hoff (b, x₂.1) hne; dsimp only at heq; rw [heq, hpk2] at this; norm_num at this
          exact Subtype.ext (congrArg Prod.snd (h1e.trans h2e.symm))
        have hcard_eq : (F_shared.attach.image fun x : {e // e ∈ F_shared} => gSh x.1 x.2).card = F_shared.card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
        rw [← hcard_eq]
        exact Finset.card_le_card hsub
      rw [← hE_eq_F] at hSh_b_lb
      exact hcover_lb.trans hSh_b_lb
    · exact Nat.zero_le _
  let PrivPairs : Finset (Fin d × Fin 12) := Finset.univ.filter fun p => ∃ k : Fin r, liuPrivate F k p
  have hPriv_card : ∃ privSet : Finset (Fin r),
      privSet.card = PrivPairs.card ∧ ∀ k ∈ privSet, ¬ liuShared F k := by
    have hchoice : ∀ p ∈ PrivPairs, ∃ k : Fin r, liuPrivate F k p := fun _ hp => (Finset.mem_filter.mp hp).2
    choose f hf using fun p (hp : p ∈ PrivPairs) => hchoice p hp
    refine ⟨PrivPairs.attach.image (fun p => f p.1 p.2), ?_, fun k hk hsh => ?_⟩
    · rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro p₁ p₂ heq
        have h1 := hf p₁.1 p₁.2
        have h2 := hf p₂.1 p₂.2
        dsimp only at heq
        rw [heq] at h1
        exact Subtype.ext (h2.2 p₁.1 h1.1)
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨_, _, hne, ha1, ha2⟩ := hsh
      have huniq := (hf p.1 p.2).2
      exact hne ((huniq _ ha1).trans (huniq _ ha2).symm)
  obtain ⟨privSet, hprivSet_card, hpriv_not_sh⟩ := hPriv_card
  let ShSet : Finset (Fin r) := Finset.univ.filter fun k => liuShared F k
  let Sh_b : Fin d → Finset (Fin r) := fun b =>
    Finset.univ.filter fun k : Fin r => liuShared F k ∧ ∃ e : Fin 24, F.g k (b, e) = 1
  have hSh_disj : ∀ b₁ b₂ : Fin d, b₁ ≠ b₂ → Disjoint (Sh_b b₁) (Sh_b b₂) := fun b₁ b₂ hne =>
    Finset.disjoint_left.mpr fun k hk1 hk2 => by
      obtain ⟨hsh, e₁, hpk1⟩ := (Finset.mem_filter.mp hk1).2
      obtain ⟨_, e₂, hpk2⟩ := (Finset.mem_filter.mp hk2).2
      obtain ⟨bPk, ePk, _, hoff, _⟩ := liuClaim1_shared_unique_peak hL F hsh
      have hb1 : b₁ = bPk := by
        by_contra hneq; have := hoff (b₁, e₁) fun h => hneq (congrArg Prod.fst h); rw [hpk1] at this; norm_num at this
      have hb2 : b₂ = bPk := by
        by_contra hneq; have := hoff (b₂, e₂) fun h => hneq (congrArg Prod.fst h); rw [hpk2] at this; norm_num at this
      exact hne (hb1.trans hb2.symm)
  have hSh_biUnion : (Finset.univ.biUnion Sh_b) ⊆ ShSet := fun k hk => by
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩
  have hShSet_lb : (∑ b : Fin d, (Sh_b b).card) ≤ ShSet.card := by
    rw [← Finset.card_biUnion fun b₁ _ b₂ _ hne => hSh_disj b₁ b₂ hne]
    exact Finset.card_le_card hSh_biUnion
  have hSum_Sh_lb : (∑ b : Fin d, (S_of b).card) + 3 ≤ ∑ b : Fin d, (Sh_b b).card := by
    have hsplit_sum := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
      (fun b => if (S_of b).Nonempty then (S_of b).card + 3 else 0) (Finset.mem_univ b₀)
    have hsplit_S := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) (fun b => (S_of b).card) (Finset.mem_univ b₀)
    have hterm_ge : (∑ b ∈ Finset.univ.erase b₀, (S_of b).card) ≤
        ∑ b ∈ Finset.univ.erase b₀, if (S_of b).Nonempty then (S_of b).card + 3 else 0 :=
      Finset.sum_le_sum fun b _ => by
        split_ifs with hne
        · omega
        · have he0 : S_of b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          simp [he0]
    have hb0_term : (if (S_of b₀).Nonempty then (S_of b₀).card + 3 else 0) = (S_of b₀).card + 3 := by
      simp [hS0_ne]
    have hsum_S_le : (∑ b : Fin d, (S_of b).card) + 3 ≤
        ∑ b : Fin d, if (S_of b).Nonempty then (S_of b).card + 3 else 0 := by linarith
    exact hsum_S_le.trans (Finset.sum_le_sum fun b _ => hSh_block_lb b)
  have hMiss_card : (Finset.univ \ PrivPairs).card = ∑ b : Fin d, (S_of b).card := by
    have hS_eq : (Finset.univ \ PrivPairs) =
        Finset.univ.biUnion fun b : Fin d => (S_of b).image fun v => (b, v) := by
      ext ⟨b, v⟩
      simp [PrivPairs, S_of]
    rw [hS_eq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun b _ => Finset.card_image_of_injective _ fun v₁ v₂ h =>
        congrArg Prod.snd h
    · intro b₁ _ b₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
        obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨v₂, _, hEq⟩ := Finset.mem_image.mp hp2
        exact hne (congrArg Prod.fst hEq).symm
  have hPriv_plus_Miss : PrivPairs.card + (Finset.univ \ PrivPairs).card = 12 * d := by
    have hdis : Disjoint PrivPairs (Finset.univ \ PrivPairs) :=
      Finset.disjoint_left.mpr fun _ hx hxs => (Finset.mem_sdiff.mp hxs).2 hx
    have hunion : PrivPairs ∪ (Finset.univ \ PrivPairs) = Finset.univ := by ext x; simp
    rw [← Finset.card_union_of_disjoint hdis, hunion, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have htotal : privSet.card + ShSet.card ≤ r := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_right.mpr fun k hkS hkP =>
      hpriv_not_sh k hkP (Finset.mem_filter.mp hkS).2)]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
  omega

open Classical in
private lemma liuClaim3_choose_block_and_cycle {d L r : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hL : 8000 ≤ L) (hr : r ≤ 13 * d)
    (F : LiuBlockFact d L r) (priv : Fin d × Fin 12 ↪ Fin r)
    (hpriv : ∀ p, liuPrivate F (priv p) p) :
    let Ext : Finset (Fin r) := Finset.univ \ (Finset.univ.image priv)
    let Exc : Finset (Fin d × Fin 12) := Finset.univ.filter fun p => ∃ k ∈ Ext, liuActive F k p
    ∃ (bStar : Fin d) (t_fn : Fin d → Fin 3) (c : Fin 6 → Bool),
      Ext.card ≤ d ∧ Exc.card ≤ 2 * Ext.card ∧
      (∀ k ∈ Ext, ∀ j : Fin 6, liuMu F t_fn k * F.g k (bStar, liuCycEdge c j) ≤ (1 / 38 : ℝ)) ∧
      (∀ p ∈ Exc, ∀ j : Fin 6, F.g (priv p) (bStar, liuCycEdge c j) ≤ (1 / 38 : ℝ)) := by
  classical
  intro Ext Exc
  have hRes_card : (Finset.univ.image priv).card = 12 * d := by
    rw [Finset.card_image_of_injective _ priv.injective, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  have hExt_card : Ext.card ≤ d := by
    have hdis : Disjoint (Finset.univ.image priv) Ext :=
      Finset.disjoint_left.mpr fun _ hx hxs => (Finset.mem_sdiff.mp hxs).2 hx
    have hunion : Finset.univ.image priv ∪ Ext = Finset.univ := by ext x; simp [Ext]
    have hsum : (Finset.univ.image priv).card + Ext.card = r := by
      rw [← Finset.card_union_of_disjoint hdis, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let pk : Fin r → Fin d × Fin 24 := fun k => Classical.choose (F.hpeak k)
  have hpk : ∀ k, F.g k (pk k) = 1 := fun k => Classical.choose_spec (F.hpeak k)
  have hact_peak : ∀ (k : Fin r) (b : Fin d) (v : Fin 12), liuActive F k (b, v) →
      (pk k).1 = b ∧ (v = liuEdgeEven (pk k).2 ∨ v = liuEdgeOdd (pk k).2) := by
    intro k b v hact
    have hb : (pk k).1 = b := by
      by_contra hne
      have hle := liuClaim1_off_support hL F hact (b' := (pk k).1) (e := (pk k).2) (Or.inl hne)
      rw [hpk k] at hle; norm_num at hle
    have hr1 : liuR (pk k).2 v = 1 := by
      rcases liuR_eq_zero_or_one (pk k).2 v with h0 | h1
      · have hle := liuClaim1_off_support hL F hact (b' := (pk k).1) (e := (pk k).2) (Or.inr h0)
        rw [hpk k] at hle; norm_num at hle
      · exact h1
    exact ⟨hb, ((liu_edge_endpoints_in_R (pk k).2 v).mp ((liuR_eq_one_iff _ _).mp hr1)).imp Eq.symm Eq.symm⟩
  have hExc_card : Exc.card ≤ 2 * Ext.card := by
    let Cover : Finset (Fin d × Fin 12) := Ext.biUnion fun k =>
      {((pk k).1, liuEdgeEven (pk k).2), ((pk k).1, liuEdgeOdd (pk k).2)}
    have hsub : Exc ⊆ Cover := fun ⟨b, v⟩ hp => by
      obtain ⟨k, hkExt, hact⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨hb, hveo⟩ := hact_peak k b v hact
      refine Finset.mem_biUnion.mpr ⟨k, hkExt, ?_⟩
      rcases hveo with rfl | rfl <;> simp [hb]
    have hcov_card : Cover.card ≤ 2 * Ext.card := by
      calc Cover.card ≤ ∑ k ∈ Ext, ({((pk k).1, liuEdgeEven (pk k).2), ((pk k).1, liuEdgeOdd (pk k).2)} :
            Finset (Fin d × Fin 12)).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Ext, 2 := Finset.sum_le_sum fun k _ => Finset.card_le_two
        _ = 2 * Ext.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact (Finset.card_le_card hsub).trans hcov_card
  let Ex_b : Fin d → Finset (Fin r) := fun b => Ext.filter fun k => (pk k).1 = b
  by_cases htwo : ∃ b0 : Fin d, 2 ≤ (Ex_b b0).card
  · obtain ⟨b0, hb0⟩ := htwo
    have hEx0_sub : Ex_b b0 ⊆ Ext := Finset.filter_subset _ _
    have hEx0_le : (Ex_b b0).card ≤ Ext.card := Finset.card_le_card hEx0_sub
    have hd_eq2 : d = 2 := by omega
    have hExt_eq2 : Ext.card = 2 := by omega
    have hEx0_eq : Ex_b b0 = Ext := Finset.eq_of_subset_of_card_le hEx0_sub (by omega)
    have hEx0_ne : (Ex_b b0).Nonempty := Finset.card_pos.mp (by omega)
    let k1 : Fin r := hEx0_ne.choose
    have hk1_mem : k1 ∈ Ex_b b0 := hEx0_ne.choose_spec
    have her_ne : ((Ex_b b0).erase k1).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hk1_mem]; omega)
    let k2 : Fin r := her_ne.choose
    have hk2_er : k2 ∈ (Ex_b b0).erase k1 := her_ne.choose_spec
    have hk2_mem : k2 ∈ Ex_b b0 := (Finset.mem_erase.mp hk2_er).2
    have hk12_ne : k1 ≠ k2 := (Finset.mem_erase.mp hk2_er).1.symm
    have hExt_pairs : ∀ k ∈ Ext, k = k1 ∨ k = k2 := fun k hk => by
      have hk0 : k ∈ Ex_b b0 := hEx0_eq ▸ hk
      by_contra hnone; push Not at hnone
      have h3_sub : ({k1, k2, k} : Finset (Fin r)) ⊆ Ex_b b0 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3_card : ({k1, k2, k} : Finset (Fin r)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact hnone.2.symm
        · simp [hk12_ne, hnone.1.symm]
      have hle := Finset.card_le_card h3_sub
      omega
    let bStar : Fin d := ⟨1 - b0.val, by have := b0.isLt; omega⟩
    have hbStar_ne : bStar ≠ b0 := fun heq => by
      have hv := congrArg Fin.val heq
      dsimp only [bStar] at hv
      have := b0.isLt; omega
    let t_fn : Fin d → Fin 3 := fun b =>
      if b = b0 then liuKillType (pk k1).2
      else if b = bStar then
        if h : ∃ e2 : Fin 24, (1 / 38 : ℝ) < F.g k2 (bStar, e2) then liuKillType h.choose else 0
      else 0
    refine ⟨bStar, t_fn, (fun _ => false), hExt_card, hExc_card, fun k hk j => ?_, fun ⟨bp, vp⟩ hp j => ?_⟩
    · rcases hact : hExt_pairs k hk with rfl | rfl
      · have hpk1_b : (pk k1).1 = b0 := (Finset.mem_filter.mp hk1_mem).2
        have ht0 : t_fn (pk k1).1 = liuKillType (pk k1).2 := by simp [t_fn, hpk1_b]
        have hmu0 : liuMu F t_fn k1 = 0 := liuMu_zero_of_kill F t_fn (by rw [hpk k1]; norm_num) ht0
        rw [hmu0, zero_mul]; norm_num
      · by_cases hex : ∃ e2 : Fin 24, (1 / 38 : ℝ) < F.g k2 (bStar, e2)
        · have ht_s : t_fn bStar = liuKillType hex.choose := by
            dsimp only [t_fn]
            simp only [hbStar_ne, ite_false, ite_true, hex, dite_true]
          have hpos : 0 < F.g k2 (bStar, hex.choose) := lt_trans (by norm_num) hex.choose_spec
          have hmu0 : liuMu F t_fn k2 = 0 := liuMu_zero_of_kill F t_fn hpos ht_s
          rw [hmu0, zero_mul]; norm_num
        · push Not at hex
          exact (mul_le_of_le_one_left (F.hg01 k2 _).1 (liuMu_le_one_of_peak F t_fn k2)).trans (hex _)
    · obtain ⟨k, hkExt, hact⟩ := (Finset.mem_filter.mp hp).2
      have hbp : (pk k).1 = bp := (hact_peak k bp vp hact).1
      have hk_ex0 : k ∈ Ex_b b0 := by rw [hEx0_eq]; exact hkExt
      have hpk_b0 : (pk k).1 = b0 := (Finset.mem_filter.mp hk_ex0).2
      have hne_bp : bStar ≠ bp := by rw [← hbp, hpk_b0]; exact hbStar_ne
      exact liuClaim1_off_support hL F (hpriv (bp, vp)).1 (b' := bStar) (e := liuCycEdge _ j) (Or.inl hne_bp)
  · push Not at htwo
    let bStar : Fin d := ⟨0, hd1⟩
    let t_fn : Fin d → Fin 3 := fun b =>
      if h : (Ex_b b).Nonempty then liuKillType (pk h.choose).2 else 0
    let c : Fin 6 → Bool :=
      if h : (Ex_b bStar).Nonempty then liuCycAvoidEdge (pk h.choose).2 else fun _ => false
    refine ⟨bStar, t_fn, c, hExt_card, hExc_card, fun k hk j => ?_, fun ⟨bp, vp⟩ hp j => ?_⟩
    · have hk_ex : k ∈ Ex_b (pk k).1 := Finset.mem_filter.mpr ⟨hk, rfl⟩
      have hne_ex : (Ex_b (pk k).1).Nonempty := ⟨k, hk_ex⟩
      have huniq : hne_ex.choose = k := by
        have hle1 : (Ex_b (pk k).1).card ≤ 1 := Nat.lt_succ_iff.mp (htwo (pk k).1)
        exact Finset.card_le_one.mp hle1 hne_ex.choose hne_ex.choose_spec k hk_ex
      have ht_kill : t_fn (pk k).1 = liuKillType (pk k).2 := by
        simp only [t_fn, hne_ex, dite_true, huniq]
      have hmu0 : liuMu F t_fn k = 0 := liuMu_zero_of_kill F t_fn (by rw [hpk k]; norm_num) ht_kill
      rw [hmu0, zero_mul]; norm_num
    · obtain ⟨k, hkExt, hact⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨hb, hveo⟩ := hact_peak k bp vp hact
      by_cases hbb : bp = bStar
      · have hk_ex : k ∈ Ex_b bStar := Finset.mem_filter.mpr ⟨hkExt, hb.trans hbb⟩
        have hne_ex : (Ex_b bStar).Nonempty := ⟨k, hk_ex⟩
        have huniq : hne_ex.choose = k := by
          have hle1 : (Ex_b bStar).card ≤ 1 := Nat.lt_succ_iff.mp (htwo bStar)
          exact Finset.card_le_one.mp hle1 hne_ex.choose hne_ex.choose_spec k hk_ex
        have hc_eq : c = liuCycAvoidEdge (pk k).2 := by
          simp only [c, hne_ex, dite_true, huniq]
        have hr0_int : liuR_int (liuCycEdge c j) vp = 0 := by
          rw [hc_eq]
          rcases hveo with rfl | rfl
          · exact (liu_cyc_avoids_edge (pk k).2 j).1
          · exact (liu_cyc_avoids_edge (pk k).2 j).2
        have hr0 : liuR (liuCycEdge c j) vp = 0 := by simp [liuR, hr0_int]
        rw [← hbb]
        exact liuClaim1_off_support hL F (hpriv (bp, vp)).1 (b' := bp) (e := liuCycEdge c j) (Or.inr hr0)
      · exact liuClaim1_off_support hL F (hpriv (bp, vp)).1 (b' := bStar) (e := liuCycEdge c j) (Or.inl (Ne.symm hbb))

open Classical in
private lemma liuClaim3_nonexc_bounds {d L r : ℕ}
    (hL : 8000 ≤ L) (hr : r ≤ 13 * d) (_hd2 : d ≤ 2)
    (F : LiuBlockFact d L r) (priv : Fin d × Fin 12 ↪ Fin r)
    (hpriv : ∀ p, liuPrivate F (priv p) p)
    (bStar : Fin d) (t_fn : Fin d → Fin 3) (c : Fin 6 → Bool) :
    let Ext : Finset (Fin r) := Finset.univ \ (Finset.univ.image priv)
    let Exc : Finset (Fin d × Fin 12) := Finset.univ.filter fun p => ∃ k ∈ Ext, liuActive F k p
    let NonExc : Fin d → Finset (Fin 12) := fun b => Finset.univ.filter fun v => (b, v) ∉ Exc
    (∀ b : Fin d, (∑ v ∈ NonExc b, liuMu F t_fn (priv (b, v))) ≤
      3 * (1 + 1 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) ∧
    (∀ b : Fin d, ∀ v ∈ NonExc b,
      |liuCycAlt c (fun e => F.g (priv (b, v)) (bStar, e))| ≤
        (if b = bStar then 25 * (1 / 210 : ℝ) + 3 / (L : ℝ) else 3 / (L : ℝ)) /
          (1 - 25 * (1 / 210 : ℝ))) := by
  intro Ext Exc NonExc
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hden_pos : (0 : ℝ) < 1 - 25 * (1 / 210 : ℝ) := by norm_num
  have hnon_act : ∀ b v, v ∈ NonExc b → ∀ j : Fin r, j ≠ priv (b, v) →
      liuLam F b v j < (1 / 210 : ℝ) := by
    intro b v hv j hne
    have hnot_exc : (b, v) ∉ Exc := (Finset.mem_filter.mp hv).2
    by_cases hj_im : j ∈ Finset.univ.image priv
    · obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hj_im
      have hp_ne : p' ≠ (b, v) := fun heq => hne (by subst heq; rfl)
      by_contra hge
      exact hp_ne ((hpriv p').2 (b, v) (not_lt.mp hge)).symm
    · have hj_ext : j ∈ Ext := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_im⟩
      by_contra hge
      exact hnot_exc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj_ext, not_lt.mp hge⟩⟩)
  have hother_self : ∀ b v, v ∈ NonExc b → ∀ e : Fin 24,
      (∑ j ∈ Finset.univ.erase (priv (b, v)), liuLam F b v j * F.g j (b, e)) ≤ 25 * (1 / 210 : ℝ) := by
    intro b v hv e
    have hcard : (Finset.univ.erase (priv (b, v))).card ≤ 25 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have h12 : 12 * d ≤ r := by
        have hle := Fintype.card_le_of_injective priv priv.injective
        simp only [Fintype.card_prod, Fintype.card_fin] at hle
        omega
      omega
    calc _ ≤ ∑ _ ∈ Finset.univ.erase (priv (b, v)), (1 / 210 : ℝ) := Finset.sum_le_sum fun j hj => by
          have hlt := hnon_act b v hv j (Finset.mem_erase.mp hj).1
          exact (mul_le_of_le_one_right (liuLam_nonneg F b v j) (F.hg01 j (b, e)).2).trans hlt.le
      _ = ((Finset.univ.erase (priv (b, v))).card : ℝ) * (1 / 210 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 25 * (1 / 210 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
  have hlam_bd : ∀ b v, v ∈ NonExc b →
      1 - 25 * (1 / 210 : ℝ) ≤ liuLam F b v (priv (b, v)) ∧
        liuLam F b v (priv (b, v)) ≤ 1 + 1 / (L : ℝ) := fun b v hv => by
    obtain ⟨ePk, hpk, hr1⟩ := liuClaim1_has_peak_on_star hL F (hpriv (b, v)).1
    have hsum := liuLam_eval hLpos F b v b ePk
    simp only [ite_true, hr1] at hsum
    have hsplit : (∑ j : Fin r, liuLam F b v j * F.g j (b, ePk)) =
        liuLam F b v (priv (b, v)) * F.g (priv (b, v)) (b, ePk) +
        ∑ j ∈ Finset.univ.erase (priv (b, v)), liuLam F b v j * F.g j (b, ePk) :=
      (Finset.add_sum_erase Finset.univ (fun j => liuLam F b v j * F.g j (b, ePk))
        (Finset.mem_univ _)).symm
    rw [hsplit, hpk, mul_one] at hsum
    have hoth := hother_self b v hv ePk
    have hoth0 : 0 ≤ ∑ j ∈ Finset.univ.erase (priv (b, v)), liuLam F b v j * F.g j (b, ePk) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (liuLam_nonneg F b v j) (F.hg01 j (b, ePk)).1
    have hx_le := div_le_div_of_nonneg_right (liuX_le_one 0 ePk) hLr.le
    have hx_ge : 0 ≤ liuX 0 ePk / (L : ℝ) := div_nonneg (by dsimp [liuX]; rcases liu_X_int_01 0 ePk with h | h <;> simp [h]) hLr.le
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun b => ?_, fun b v hv => ?_⟩
  · have hmass_node : ∀ v ∈ NonExc b,
        4 * ((1 - 25 * (1 / 210 : ℝ)) / (1 + 1 / (L : ℝ))) ≤ ∑ e : Fin 24, F.g (priv (b, v)) (b, e) := by
      intro v hv
      let Est := Finset.univ.filter fun e : Fin 24 => liuR_int e v = 1
      have hEst_card : Est.card = 4 := liu_deg_four v
      have hlbd := (hlam_bd b v hv).2
      have h1L_pos : (0 : ℝ) < 1 + 1 / (L : ℝ) := by positivity
      have hedge_ge : ∀ e ∈ Est, (1 - 25 * (1 / 210 : ℝ)) / (1 + 1 / (L : ℝ)) ≤ F.g (priv (b, v)) (b, e) := by
        intro e he
        have hr1 : liuR e v = 1 := by simp [liuR, (Finset.mem_filter.mp he).2]
        have hsum := liuLam_eval hLpos F b v b e
        simp only [ite_true, hr1] at hsum
        have hsplit : (∑ j : Fin r, liuLam F b v j * F.g j (b, e)) =
            liuLam F b v (priv (b, v)) * F.g (priv (b, v)) (b, e) +
            ∑ j ∈ Finset.univ.erase (priv (b, v)), liuLam F b v j * F.g j (b, e) :=
          (Finset.add_sum_erase Finset.univ (fun j => liuLam F b v j * F.g j (b, e))
            (Finset.mem_univ _)).symm
        rw [hsplit] at hsum
        have hoth := hother_self b v hv e
        have hx0 : 0 ≤ liuX 0 e / (L : ℝ) := div_nonneg (by dsimp [liuX]; rcases liu_X_int_01 0 e with h | h <;> simp [h]) hLr.le
        have hprod : 1 - 25 * (1 / 210 : ℝ) ≤ (1 + 1 / (L : ℝ)) * F.g (priv (b, v)) (b, e) := by
          have : liuLam F b v (priv (b, v)) * F.g (priv (b, v)) (b, e) ≤
              (1 + 1 / (L : ℝ)) * F.g (priv (b, v)) (b, e) :=
            mul_le_mul_of_nonneg_right hlbd (F.hg01 _ _).1
          linarith
        exact (div_le_iff₀ h1L_pos).mpr (by linarith)
      have hsub : (∑ e ∈ Est, F.g (priv (b, v)) (b, e)) ≤ ∑ e : Fin 24, F.g (priv (b, v)) (b, e) :=
        Finset.sum_le_univ_sum_of_nonneg fun e => (F.hg01 _ _).1
      calc 4 * ((1 - 25 * (1 / 210 : ℝ)) / (1 + 1 / (L : ℝ)))
          = ∑ _ ∈ Est, ((1 - 25 * (1 / 210 : ℝ)) / (1 + 1 / (L : ℝ))) := by
            rw [Finset.sum_const, hEst_card, nsmul_eq_mul]; ring
        _ ≤ ∑ e ∈ Est, F.g (priv (b, v)) (b, e) := Finset.sum_le_sum hedge_ge
        _ ≤ ∑ e : Fin 24, F.g (priv (b, v)) (b, e) := hsub
    have htotal12 : (∑ v ∈ NonExc b, liuMu F t_fn (priv (b, v)) * ∑ e : Fin 24, F.g (priv (b, v)) (b, e)) ≤ 12 := by
      have hinj : (Finset.univ.image fun v : NonExc b => priv (b, v.1)) ⊆ Finset.univ := Finset.subset_univ _
      calc (∑ v ∈ NonExc b, liuMu F t_fn (priv (b, v)) * ∑ e : Fin 24, F.g (priv (b, v)) (b, e))
          = ∑ v ∈ NonExc b, ∑ e : Fin 24, liuMu F t_fn (priv (b, v)) * F.g (priv (b, v)) (b, e) := by
            refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
        _ = ∑ e : Fin 24, ∑ v ∈ NonExc b, liuMu F t_fn (priv (b, v)) * F.g (priv (b, v)) (b, e) :=
            Finset.sum_comm
        _ ≤ ∑ e : Fin 24, ∑ k : Fin r, liuMu F t_fn k * F.g k (b, e) := Finset.sum_le_sum fun e _ => by
            let fSum : Fin r → ℝ := fun k => liuMu F t_fn k * F.g k (b, e)
            let im := (NonExc b).image fun v => priv (b, v)
            have hbij : (∑ v ∈ NonExc b, fSum (priv (b, v))) = ∑ k ∈ im, fSum k :=
              (Finset.sum_image (f := fSum) fun v₁ _ v₂ _ heq => congrArg Prod.snd (priv.injective heq)).symm
            change (∑ v ∈ NonExc b, fSum (priv (b, v))) ≤ ∑ k : Fin r, fSum k
            rw [hbij]
            exact Finset.sum_le_univ_sum_of_nonneg fun k =>
              mul_nonneg (liuMu_nonneg F t_fn k) (F.hg01 k (b, e)).1
        _ = ∑ e : Fin 24, liuX (t_fn b) e := Finset.sum_congr rfl fun e _ => liuMu_eval F t_fn b e
        _ = 12 := by dsimp only [liuX]; exact_mod_cast liu_X_total_weight_12 (t_fn b)
    have hmul_le : (4 * ((1 - 25 * (1 / 210 : ℝ)) / (1 + 1 / (L : ℝ)))) *
        (∑ v ∈ NonExc b, liuMu F t_fn (priv (b, v))) ≤ 12 := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ v ∈ NonExc b, liuMu F t_fn (priv (b, v)) * ∑ e : Fin 24, F.g (priv (b, v)) (b, e) :=
            Finset.sum_le_sum fun v hv => by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hmass_node v hv) (liuMu_nonneg F t_fn _)
        _ ≤ 12 := htotal12
    have hc_pos : 0 < 4 * ((1 - 25 * (1 / 210 : ℝ)) / (1 + 1 / (L : ℝ))) := by positivity
    have hdiv := (le_div_iff₀' hc_pos).mpr hmul_le
    calc (∑ v ∈ NonExc b, liuMu F t_fn (priv (b, v)))
        ≤ 12 / (4 * ((1 - 25 * (1 / 210 : ℝ)) / (1 + 1 / (L : ℝ)))) := hdiv
      _ = 3 * (1 + 1 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ)) := by field_simp; ring
  · have hlam_ge := (hlam_bd b v hv).1
    have hlam0 : 0 ≤ liuLam F b v (priv (b, v)) := liuLam_nonneg F b v _
    have hscaled : liuLam F b v (priv (b, v)) * |liuCycAlt c fun e => F.g (priv (b, v)) (bStar, e)| =
        |liuCycAlt c fun e => liuLam F b v (priv (b, v)) * F.g (priv (b, v)) (bStar, e)| := by
      rw [liuCycAlt_smul, abs_mul, abs_of_nonneg hlam0]
    by_cases hbb : b = bStar
    · subst hbb
      have hpert : |liuCycAlt c fun e => liuLam F b v (priv (b, v)) * F.g (priv (b, v)) (b, e)| ≤
          25 * (1 / 210 : ℝ) + 3 * (1 / (L : ℝ)) := by
        refine liuCycAlt_abs_R_perturb c v _ (by norm_num) (by positivity) fun j => ?_
        let e := liuCycEdge c j
        have hsum := liuLam_eval hLpos F b v b e
        simp only [ite_true] at hsum
        have hsplit : (∑ k : Fin r, liuLam F b v k * F.g k (b, e)) =
            liuLam F b v (priv (b, v)) * F.g (priv (b, v)) (b, e) +
            ∑ k ∈ Finset.univ.erase (priv (b, v)), liuLam F b v k * F.g k (b, e) :=
          (Finset.add_sum_erase Finset.univ (fun k => liuLam F b v k * F.g k (b, e))
            (Finset.mem_univ _)).symm
        rw [hsplit] at hsum
        have hoth := hother_self b v hv e
        have hoth0 : 0 ≤ ∑ k ∈ Finset.univ.erase (priv (b, v)), liuLam F b v k * F.g k (b, e) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (liuLam_nonneg F b v k) (F.hg01 k (b, e)).1
        have hx0 : 0 ≤ liuX 0 e / (L : ℝ) := div_nonneg (by dsimp [liuX]; rcases liu_X_int_01 0 e with h | h <;> simp [h]) hLr.le
        have hx1 : liuX 0 e / (L : ℝ) ≤ 1 / (L : ℝ) := div_le_div_of_nonneg_right (liuX_le_one 0 e) hLr.le
        constructor
        · rcases liuR_eq_zero_or_one e v with h0 | h1
          · rw [h0]; simp only [mul_zero, neg_zero, sub_zero]
            exact mul_nonneg hlam0 (F.hg01 _ _).1
          · rw [h1]; linarith
        · linarith
      rw [← hscaled, show 3 * (1 / (L : ℝ)) = 3 / (L : ℝ) by ring] at hpert
      simp only [ite_true]
      rw [le_div_iff₀ hden_pos]
      have hmul_le := mul_le_mul_of_nonneg_right hlam_ge (abs_nonneg (liuCycAlt c fun e => F.g (priv (b, v)) (b, e)))
      linarith
    · have hbd0 : |liuCycAlt c fun e => liuLam F b v (priv (b, v)) * F.g (priv (b, v)) (bStar, e)| ≤
          3 * (1 / (L : ℝ)) := by
        refine liuCycAlt_abs_le_3 c _ (by positivity) fun j => ?_
        let e := liuCycEdge c j
        have hsingle : liuLam F b v (priv (b, v)) * F.g (priv (b, v)) (bStar, e) ≤
            ∑ k : Fin r, liuLam F b v k * F.g k (bStar, e) :=
          Finset.single_le_sum (fun k _ => mul_nonneg (liuLam_nonneg F b v k) (F.hg01 k (bStar, e)).1)
            (Finset.mem_univ _)
        have hif : (if bStar = b then liuR e v else 0) = 0 := by
          split_ifs with h
          · exact absurd h.symm hbb
          · rfl
        rw [liuLam_eval hLpos F b v bStar e, hif, zero_add] at hsingle
        exact ⟨mul_nonneg hlam0 (F.hg01 _ _).1,
          hsingle.trans (div_le_div_of_nonneg_right (liuX_le_one 0 e) hLr.le)⟩
      rw [← hscaled, show 3 * (1 / (L : ℝ)) = 3 / (L : ℝ) by ring] at hbd0
      simp only [hbb, ite_false]
      rw [le_div_iff₀ hden_pos]
      have hmul_le := mul_le_mul_of_nonneg_right hlam_ge (abs_nonneg (liuCycAlt c fun e => F.g (priv (b, v)) (bStar, e)))
      linarith

open Classical in
private lemma prop9_core {d L r : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hL : 8000 ≤ L)
    (hr : r ≤ 13 * d) (F : LiuBlockFact d L r) : False := by
  obtain ⟨priv, hpriv⟩ := liuClaim2_exists_priv_inj hd2 hL hr F
  let Ext : Finset (Fin r) := Finset.univ \ (Finset.univ.image priv)
  let Exc : Finset (Fin d × Fin 12) := Finset.univ.filter fun p => ∃ k ∈ Ext, liuActive F k p
  let NonExc : Fin d → Finset (Fin 12) := fun b => Finset.univ.filter fun v => (b, v) ∉ Exc
  obtain ⟨bStar, t_fn, c, hExt_card, hExc_card, hExt_bd, hExc_bd⟩ :=
    liuClaim3_choose_block_and_cycle hd1 hd2 hL hr F priv hpriv
  obtain ⟨hNonExc_mu, hNonExc_cyc⟩ :=
    liuClaim3_nonexc_bounds hL hr hd2 F priv hpriv bStar t_fn c
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hsum_eq : (1 : ℝ) = ∑ k : Fin r, liuMu F t_fn k * liuCycAlt c (fun e => F.g k (bStar, e)) := by
    rw [← liuCycAlt_X_eq_one c (t_fn bStar)]
    have hmu : (fun e => liuX (t_fn bStar) e) = fun e => ∑ k : Fin r, liuMu F t_fn k * F.g k (bStar, e) :=
      funext fun e => (liuMu_eval F t_fn bStar e).symm
    rw [hmu, liuCycAlt_sum]
    exact Finset.sum_congr rfl fun k _ => liuCycAlt_smul c (liuMu F t_fn k) _
  have htri : (1 : ℝ) ≤ ∑ k : Fin r, liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))| := by
    calc (1 : ℝ) = |∑ k : Fin r, liuMu F t_fn k * liuCycAlt c (fun e => F.g k (bStar, e))| := by
          rw [← hsum_eq, abs_one]
      _ ≤ ∑ k : Fin r, |liuMu F t_fn k * liuCycAlt c (fun e => F.g k (bStar, e))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin r, liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))| :=
          Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (liuMu_nonneg F t_fn k)]
  let ExcSet : Finset (Fin r) := Exc.image priv
  let NonExcPairs : Finset (Fin d × Fin 12) := Finset.univ \ Exc
  let NonExcSet : Finset (Fin r) := NonExcPairs.image priv
  have hdis_EE : Disjoint Ext ExcSet := Finset.disjoint_right.mpr fun k hkE hkExt => by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hkE
    exact (Finset.mem_sdiff.mp hkExt).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hdis_EN : Disjoint (Ext ∪ ExcSet) NonExcSet := Finset.disjoint_right.mpr fun k hkN hkU => by
    obtain ⟨p, hpN, rfl⟩ := Finset.mem_image.mp hkN
    rcases Finset.mem_union.mp hkU with hkExt | hkE
    · exact (Finset.mem_sdiff.mp hkExt).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · obtain ⟨q, hqE, heq⟩ := Finset.mem_image.mp hkE
      have hpq := priv.injective heq
      rw [hpq] at hqE
      exact (Finset.mem_sdiff.mp hpN).2 hqE
  have hunion_all : (Ext ∪ ExcSet) ∪ NonExcSet = Finset.univ := by
    ext k; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases him : k ∈ Finset.univ.image priv
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp him
      by_cases hpE : p ∈ Exc
      · exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hpE))
      · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpE⟩))
    · exact Or.inl (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, him⟩))
  have hsplit3 : (∑ k : Fin r, liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))|) =
      (∑ k ∈ Ext, liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))|) +
      (∑ k ∈ ExcSet, liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))|) +
      (∑ k ∈ NonExcSet, liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))|) := by
    rw [← hunion_all, Finset.sum_union hdis_EN, Finset.sum_union hdis_EE]
  have hbd_Ext : (∑ k ∈ Ext, liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))|) ≤ 6 * (1 / 38 : ℝ) := by
    calc _ ≤ ∑ _ ∈ Ext, 3 * (1 / 38 : ℝ) := Finset.sum_le_sum fun k hk =>
          (liuCycAlt_abs_le_3 c (fun e => liuMu F t_fn k * F.g k (bStar, e)) (by norm_num)
            (fun j => ⟨mul_nonneg (liuMu_nonneg F t_fn k) (F.hg01 k _).1, hExt_bd k hk j⟩)).trans' (by
              rw [liuCycAlt_smul, abs_mul, abs_of_nonneg (liuMu_nonneg F t_fn k)])
      _ = (Ext.card : ℝ) * (3 * (1 / 38 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (3 * (1 / 38 : ℝ)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (hExt_card.trans hd2)) (by norm_num)
      _ = 6 * (1 / 38 : ℝ) := by ring
  have hbd_Exc : (∑ k ∈ ExcSet, liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))|) ≤ 12 * (1 / 38 : ℝ) := by
    have hcard_ExcSet : ExcSet.card ≤ 4 := by
      have hle1 : ExcSet.card ≤ Exc.card := Finset.card_image_le
      have hle2 : Exc.card ≤ 2 * Ext.card := by convert hExc_card
      have hExt2 : Ext.card ≤ 2 := by convert hExt_card.trans hd2
      omega
    calc _ ≤ ∑ _ ∈ ExcSet, 3 * (1 / 38 : ℝ) := Finset.sum_le_sum fun k hk => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
          have hcyc : |liuCycAlt c fun e => F.g (priv p) (bStar, e)| ≤ 3 * (1 / 38 : ℝ) :=
            liuCycAlt_abs_le_3 c _ (by norm_num) fun j => ⟨(F.hg01 _ _).1, hExc_bd p hp j⟩
          calc liuMu F t_fn (priv p) * |liuCycAlt c fun e => F.g (priv p) (bStar, e)|
              ≤ 1 * |liuCycAlt c fun e => F.g (priv p) (bStar, e)| :=
                mul_le_mul_of_nonneg_right (liuMu_le_one_of_peak F t_fn _) (abs_nonneg _)
            _ ≤ 3 * (1 / 38 : ℝ) := by linarith
      _ = (ExcSet.card : ℝ) * (3 * (1 / 38 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (3 * (1 / 38 : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ExcSet) (by norm_num)
      _ = 12 * (1 / 38 : ℝ) := by ring
  have hNE_eq : NonExcSet = Finset.univ.biUnion fun b : Fin d => (NonExc b).image fun v => priv (b, v) := by
    ext k; simp only [NonExcSet, NonExcPairs, NonExc, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨⟨b, v⟩, hno, rfl⟩; exact ⟨b, v, hno, rfl⟩
    · rintro ⟨b, v, hno, rfl⟩; exact ⟨(b, v), hno, rfl⟩
  have hNE_disj : ∀ b₁ b₂ : Fin d, b₁ ≠ b₂ →
      Disjoint ((NonExc b₁).image fun v => priv (b₁, v)) ((NonExc b₂).image fun v => priv (b₂, v)) :=
    fun b₁ b₂ hne => Finset.disjoint_left.mpr fun k hk1 hk2 => by
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hk1
      obtain ⟨v₂, _, heq⟩ := Finset.mem_image.mp hk2
      exact hne (congrArg Prod.fst (priv.injective heq).symm)
  have hblock_sum : ∀ b : Fin d,
      (∑ k ∈ (NonExc b).image fun v => priv (b, v), liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))|) ≤
        (3 * (1 + 1 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) *
        ((if b = bStar then 25 * (1 / 210 : ℝ) + 3 / (L : ℝ) else 3 / (L : ℝ)) /
          (1 - 25 * (1 / 210 : ℝ))) := fun b => by
    rw [Finset.sum_image (f := fun k => liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))|)
      fun v₁ _ v₂ _ heq => congrArg Prod.snd (priv.injective heq)]
    have hmul_pos : (0 : ℝ) ≤ (if b = bStar then 25 * (1 / 210 : ℝ) + 3 / (L : ℝ) else 3 / (L : ℝ)) /
        (1 - 25 * (1 / 210 : ℝ)) := by
      split_ifs <;> positivity
    calc _ ≤ ∑ v ∈ NonExc b, liuMu F t_fn (priv (b, v)) *
          ((if b = bStar then 25 * (1 / 210 : ℝ) + 3 / (L : ℝ) else 3 / (L : ℝ)) /
            (1 - 25 * (1 / 210 : ℝ))) :=
          Finset.sum_le_sum fun v hv =>
            mul_le_mul_of_nonneg_left (hNonExc_cyc b v hv) (liuMu_nonneg F t_fn _)
      _ = (∑ v ∈ NonExc b, liuMu F t_fn (priv (b, v))) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hNonExc_mu b) hmul_pos
  have hbd_NonExc : (∑ k ∈ NonExcSet, liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))|) ≤
      3 * (1 + 1 / (L : ℝ)) * (25 * (1 / 210 : ℝ) + 6 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ)) ^ 2 := by
    rw [hNE_eq, Finset.sum_biUnion fun b₁ _ b₂ _ hne => hNE_disj b₁ b₂ hne,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ bStar)]
    have hbStar := hblock_sum bStar
    simp only [ite_true] at hbStar
    have hrest_pos : (0 : ℝ) ≤ (3 * (1 + 1 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) *
        ((3 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) := by positivity
    have hrest : (∑ b ∈ Finset.univ.erase bStar,
        ∑ k ∈ (NonExc b).image fun v => priv (b, v), liuMu F t_fn k * |liuCycAlt c (fun e => F.g k (bStar, e))|) ≤
        (3 * (1 + 1 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) * ((3 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) := by
      have her_card : (Finset.univ.erase bStar).card ≤ 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      calc _ ≤ ∑ _ ∈ Finset.univ.erase bStar,
            (3 * (1 + 1 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) * ((3 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) :=
            Finset.sum_le_sum fun b hb => by
              have hne := (Finset.mem_erase.mp hb).1
              simpa [hne] using hblock_sum b
        _ = ((Finset.univ.erase bStar).card : ℝ) *
            ((3 * (1 + 1 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) * ((3 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ)))) :=
            by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * ((3 * (1 + 1 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) * ((3 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ)))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast her_card) hrest_pos
        _ = _ := one_mul _
    calc _ ≤ (3 * (1 + 1 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) *
            ((25 * (1 / 210 : ℝ) + 3 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) +
            (3 * (1 + 1 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) *
            ((3 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ))) := add_le_add hbStar hrest
      _ = 3 * (1 + 1 / (L : ℝ)) * (25 * (1 / 210 : ℝ) + 6 / (L : ℝ)) / (1 - 25 * (1 / 210 : ℝ)) ^ 2 := by
            ring
  have h1_lt := liu_c3_lt_one L hL
  linarith only [htri, hsplit3, hbd_Ext, hbd_Exc, hbd_NonExc, h1_lt]

/-- Unified sharpened `ℓ₁`-Proposition 9 for `d ∈ {1, 2}` and ALL `L ≥ 8000` (with `d = 2` Claim 3 block split). -/
theorem prop9_liuSBlock_lb (d L : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hL : 8000 ≤ L) :
    13 * d + 1 ≤ nonnegRank (liuSBlock d L) := by
  by_contra hlt
  have hr : nonnegRank (liuSBlock d L) ≤ 13 * d := by omega
  obtain ⟨Fraw, hmin⟩ := exists_minimal_nonnegFact (liuSBlock d L) (liuSBlock_nonneg d L)
  exact prop9_core hd1 hd2 hL hr (ofMinimalLiuFact hd1 Fraw hmin)

/-- **Theorem A2**: exact nonnegative ranks `14` and `27` of `M_{01}(L)` and `M_{01}(L) ⊗_1 M_{01}(L)`
    for ALL `L ≥ 8000`. -/
theorem theorem_A2_liu_M01_exact_ranks (L : ℕ) (hL : 8000 ≤ L) :
    nonnegRank (liuEdgeSlack L) = 14 ∧
      nonnegRank (oneProduct (liuEdgeSlack L) (liuEdgeSlack L)) = 27 := by
  obtain ⟨_, _, hle1, hle2⟩ := liu_S_submatrix_of_M01 L
  have h14_ub : nonnegRank (liuEdgeSlack L) ≤ 14 := liu_M01_nonnegRank_le_14 L
  have h27_ub : nonnegRank (oneProduct (liuEdgeSlack L) (liuEdgeSlack L)) ≤ 27 :=
    liu_M01_sq_nonnegRank_le_27 L
  have h14_lb : 14 ≤ nonnegRank (liuSMatrix L) := by
    have h := prop9_liuSBlock_lb 1 L le_rfl (by omega) hL
    rw [nonnegRank_liuSBlock_one] at h; exact h
  have h27_lb : 27 ≤ nonnegRank (oneProduct (liuSMatrix L) (liuSMatrix L)) := by
    have h := prop9_liuSBlock_lb 2 L (by omega) le_rfl hL
    rw [nonnegRank_liuSBlock_two] at h; exact h
  exact ⟨by omega, by omega⟩

end Prop9AndTheoremA2Section

end Phase6Mathlib.ZeroOneXC