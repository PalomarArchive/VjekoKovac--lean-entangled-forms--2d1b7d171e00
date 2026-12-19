module

public import Entangled.PlaneRareWord
public import Entangled.PlaneColumnLog

/-!
# Allowing bounded rather than probability column masses

If each column measure can have mass up to C², enlarge the row radius
by Cⁿ and each of the n edge matrices by Cⁿ⁻¹. This preserves the
product block and all its Gram variations. The individual Hessian
charges increase by at most C⁴⁽ⁿ⁻¹⁾, independently of the grid.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {V D : Type} [DecidableEq V] [Fintype D] [DecidableEq D]
    {C δ : ℝ} {a : D → ℝ} {s : Finset V} {F : V → Matrix D D ℝ}

omit [DecidableEq V] in
theorem enlarged_edge {c : ℝ} (hd : 0 < δ) (hc : 1 ≤ c) (A : Matrix D D ℝ) (z : D → ℝ) :
    gramHessian δ (c • A) (corr (c • A) z) ≤ c^4 * gramHessian δ A (corr A z) := by
  have he : corr (c • A) z = (c^2) • corr A z := by
    rw [corr, corr, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, sq]
  have ho : gramOrder 1 A (c • A) := by
    intro x
    rw [one_mul, vecMul_smul]
    apply sum_le_sum
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hc)
  rw [he, hessian_smul, show (c^2)^2 = c^4 by ring]
  exact mul_le_mul_of_nonneg_left
    (by simpa using hessian_order hd le_rfl ho (corr A z)) (by positivity)

omit [DecidableEq V] [Fintype D] [DecidableEq D] in
theorem block_enlarge (hc : 1 ≤ C) (s : Finset V)
    (a : D → ℝ) (F : V → Matrix D D ℝ) :
    block (fun x => C^s.card * a x) (fun i => (C^(s.card-1)) • F i) s =
      block a F s := by
  by_cases h : s = ∅
  · rw [h]; simp
  have hs : s.Nonempty := nonempty_iff_ne_empty.mpr h
  have hp := zero_lt_one.trans_le hc
  have h0 : C^s.card = C^(s.card-1) * C := by
    rw [← pow_succ, Nat.sub_add_cancel (card_pos.mpr hs)]
  ext x y
  have he (i : s) : ((C ^ (s.card - 1)) • F i.val : Matrix D D ℝ) x (y i) /
      (C ^ s.card * a x) = C⁻¹ * (F i.val x (y i) / a x) := by
    rw [Matrix.smul_apply, smul_eq_mul, h0, mul_assoc (C ^ _), mul_div_mul_left _ _
      (pow_ne_zero _ hp.ne'), div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv]
    ring
  simp only [block, grouped, Matrix.of_apply, Pi.one_apply, mul_one, he,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, inv_pow]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), one_mul]

theorem word_enlarge (hc : 1 ≤ C) (s : Finset V)
    (a : D → ℝ) (F : V → Matrix D D ℝ) (d : V → D → ℝ) :
    word (fun x => C^s.card * a x) (fun i => (C^(s.card-1)) • F i) s d =
      word a F s d := by
  rw [← corr_block, ← corr_block, block_enlarge hc s]

omit [DecidableEq V] [DecidableEq D] in
theorem row_enlarge
    (hf : ∀ i ∈ s, ∀ x, rowSq (F i) x ≤ (C * a x)^2) (i : V) (hi : i ∈ s) (x : D) :
    rowSq ((C^(s.card-1)) • F i) x ≤ (C^s.card * a x)^2 := by
  have hs : s.Nonempty := ⟨i,hi⟩
  have he : C^s.card = C^(s.card-1) * C := by
    rw [← pow_succ, Nat.sub_add_cancel (card_pos.mpr hs)]
  rw [he, mul_assoc, mul_pow]
  simp only [rowSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  simpa only [rowSq, mul_pow] using mul_le_mul_of_nonneg_left (hf i hi x) (sq_nonneg (C^(s.card-1)))

omit [DecidableEq V] in
theorem edgeCost_enlarge (hd : 0 < δ) (hc : 1 ≤ C)
    (F : V → Matrix D D ℝ) (s : Finset V) (d : V → D → ℝ) :
    edgeCost δ (fun i => (C^(s.card-1)) • F i) s d ≤
      (C^(s.card-1))^4 * edgeCost δ F s d := by
  rw [edgeCost, edgeCost, mul_sum]
  exact sum_le_sum fun i _ => enlarged_edge hd (one_le_pow₀ hc) (F i) (d i)

end Entangled.Spectral
