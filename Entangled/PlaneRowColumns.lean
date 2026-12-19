module

public import Entangled.PlaneRowTwo
public import Entangled.MovePathWindow

/-!
# Summing products of column masses with one distinguished coordinate

The marginal in the distinguished coordinate costs at most the Schur
constant. Each remaining coordinate costs only its total mass. This
proves the hypotheses of the weighted off-diagonal split directly
on the Gaussian cell matrices.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Finset Matrix Real

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    {μ : D → ℝ} {ν : I → D → ℝ} {F : I → D → D → ℝ} {B : ℝ}

theorem marginal_prod (hn : ∀ i x, 0 ≤ ν i x) (hb : ∀ i, ∑ x, ν i x ≤ B)
    (j : I) (w : D → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x * ν j x ≤ B) :
    (∑ y : I → D, w (y j) * ∏ i, ν i (y i)) ≤ B ^ Fintype.card I := by
  let f (i : I) (x : D) := (if i = j then w x else 1) * ν i x
  have he (y : I → D) : w (y j) * ∏ i, ν i (y i) = ∏ i, f i (y i) := by
    simp only [f, prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [he]
  rw [← Fintype.prod_sum, ← card_univ (α := I), ← Finset.prod_const]
  apply prod_le_prod₀
  · intro i _
    exact sum_nonneg fun x _ => mul_nonneg (by split; exact hw _; exact zero_le_one) (hn _ _)
  · intro i _
    by_cases h : i = j
    · subst i
      simpa only [f, ite_true] using hs
    simpa only [f, ite_eq_right h, one_mul] using hb i

omit [DecidableEq I] in
theorem massBlock_col (hm : ∀ x, 0 ≤ μ x) (hn : ∀ i x, 0 ≤ ν i x)
    (hr : ∑ x, μ x ≤ B) (hf : ∀ i x y, |F i x y| ≤ 1) (y : I → D) :
    rowSq (massBlock μ ν F)ᵀ y ≤ B * ∏ i, ν i (y i) := by
  have hc := prod_nonneg (s := univ) (fun i _ => hn i (y i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr hc)
  rw [rowSq, Finset.sum_mul]
  refine sum_le_sum fun x _ => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (massBlock_path_entry μ ν hf x y) 2
  simpa only [sq_abs, mul_pow, ← prod_pow, sq_sqrt (hm _), sq_sqrt (hn _ _),
    transpose_apply] using h

theorem weighted_massBlock_col (hm : ∀ x, 0 ≤ μ x) (hn : ∀ i x, 0 ≤ ν i x)
    (hr : ∑ x, μ x ≤ B) (hb : ∀ i, ∑ x, ν i x ≤ B)
    (hf : ∀ i x y, |F i x y| ≤ 1) (j : I) (w : D → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x * ν j x ≤ B) :
    (∑ y : I → D, w (y j) * rowSq (massBlock μ ν F)ᵀ y) ≤ B ^ (Fintype.card I + 1) := by
  have hB := (sum_nonneg fun x _ => hm x).trans hr
  rw [pow_succ']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (marginal_prod hn hb j w hw hs) hB)
  rw [Finset.mul_sum]
  exact sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left (massBlock_col hm hn hr hf y)
    (hw _)).trans_eq (mul_left_comm _ _ _)

end Entangled.Spectral
