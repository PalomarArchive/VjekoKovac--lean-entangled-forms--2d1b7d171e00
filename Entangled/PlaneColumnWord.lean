module

public import Entangled.PlaneColumnTrace
public import Entangled.PlaneColumnScale

/-!
# Single-edge estimates for the actual mixed Gram variations

A first insertion is represented by the word on one block. The joint
insertion is zero across blocks, and otherwise only the block containing
both indices contributes. The row-square constants may exceed one.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Column
open Spectral Matrix Finset

variable {V D J : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {δ C b : ℝ} {a : D → ℝ} {F : V → Matrix D D ℝ}
    {d : V → D → ℝ} {A : Matrix D J ℝ} {z : V → J → ℝ}

/-- Location of the nonzero Gram variations inside a star. -/
structure Words (a : D → ℝ) (F : V → Matrix D D ℝ) (d : V → D → ℝ)
    (A : Matrix D J ℝ) (z : V → J → ℝ) : Prop where
  one : ∀ i, corr A (z i) = 0 ∨ ∃ s : Finset V, i ∈ s ∧ dominated (block a F s) A ∧
    corr A (z i) = word a F s (chooseDir d {i})
  pair : ∀ i j, i ≠ j → corr A (z i * z j) = 0 ∨
    ∃ s : Finset V, i ∈ s ∧ j ∈ s ∧ dominated (block a F s) A ∧
      corr A (z i * z j) = word a F s (chooseDir d {i,j})

def edgeHessian (δ : ℝ) (F : V → Matrix D D ℝ) (d : V → D → ℝ) (i : V) :=
  gramHessian δ (F i) (corr (F i) (d i))

omit [DecidableEq V] in
theorem enlarged_edge_uniform (hd : 0 < δ) (hc : 1 ≤ C) (s : Finset V) (i : V) :
    gramHessian δ ((C^(s.card-1)) • F i) (corr ((C^(s.card-1)) • F i) (d i)) ≤
      (C^Fintype.card V)^4 * edgeHessian δ F d i := by
  refine (enlarged_edge hd (one_le_pow₀ hc) (F i) (d i)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ hc ((Nat.sub_le _ _).trans (card_le_univ s))) _) (gramHessian_nonneg hd _ _)

namespace Words
variable (h : Words a F d A z) (hd : 0 < δ) (hc : 1 ≤ C)
    (ha : ∀ x, 0 < a x) (hf : ∀ i x, rowSq (F i) x ≤ (C * a x)^2)

include h hd hc ha hf

theorem pure (i : V) :
    gramHessian δ A (corr A (z i)) ≤
      24 * logSize δ A * ((C^Fintype.card V)^4 * edgeHessian δ F d i) := by
  have hl := zero_le_one.trans (one_le_logSize hd A)
  rcases h.one i with hz | ⟨s,hi,hs,he⟩
  · rw [hz, show gramHessian δ A 0 = 0 by simpa using hessian_smul δ 0 A 0]
    have hn : 0 ≤ edgeHessian δ F d i := gramHessian_nonneg hd _ _
    positivity
  have hx := word_pure (fun x => mul_pos (pow_pos (zero_lt_one.trans_le hc) s.card) (ha x))
    (row_enlarge (s := s) (fun k _ => hf k))
    (show dominated _ A from by rw [block_enlarge hc s]; exact hs) hd hi d
  rw [word_enlarge hc s] at hx
  rw [he]
  exact hx.2.trans (mul_le_mul_of_nonneg_left (enlarged_edge_uniform hd hc s i) (by positivity))

theorem pair_log (hA : ∀ x, rowSq A x ≤ (2 * (C * a x))^2) {i j : V} (hne : i ≠ j) :
    |logPair δ A (corr A (z i * z j))| ≤ 128 * logSize δ A *
      Real.sqrt (((C^Fintype.card V)^4 * edgeHessian δ F d i) *
        ((C^Fintype.card V)^4 * edgeHessian δ F d j)) := by
  have hl := zero_le_one.trans (one_le_logSize hd A)
  rcases h.pair i j hne with hz | ⟨s,hi,hj,hs,he⟩
  · rw [hz, show logPair δ A 0 = 0 by simp [logPair], abs_zero]
    positivity
  have ha' (x : D) : rowSq A x ≤ (2 * (C^s.card * a x))^2 := by
    refine (hA x).trans (pow_le_pow_left₀ (mul_nonneg zero_le_two
      (mul_nonneg (zero_le_one.trans hc) (ha x).le)) ?_ _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hc (card_pos.mpr ⟨i,hi⟩).ne') (ha x).le) zero_le_two
  have hu (k) (hk : k ∈ (s.erase i).erase j) (y : D) :
      |chooseDir d {i,j} k y| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hk
    simp [chooseDir, h₁, (mem_erase.mp h₂).1]
  have hx := word_mixed (fun x => mul_pos (pow_pos (zero_lt_one.trans_le hc) s.card) (ha x))
    (row_enlarge (s := s) (fun k _ => hf k)) ha'
    (show dominated _ A from by rw [block_enlarge hc s]; exact hs) hd (le_refl 1) hi hj hne _ hu
  rw [word_enlarge hc s, one_pow, mul_one, show chooseDir d {i,j} i = d i by simp [chooseDir],
    show chooseDir d {i,j} j = d j by simp [chooseDir]] at hx
  rw [he]
  exact hx.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul (enlarged_edge_uniform hd hc s i) (enlarged_edge_uniform hd hc s j)
      (gramHessian_nonneg hd _ _)
      ((gramHessian_nonneg hd _ _).trans (enlarged_edge_uniform hd hc s i)))) (by positivity))

theorem mixed (hA : ∀ x, rowSq A x ≤ (2 * (C * a x))^2)
    (hd' : δ ≤ 1/2) (hb : energy A ≤ b^2) {i j : V} (hne : i ≠ j) :
    |logPair δ A (corr A (z i * z j)) +
      polarization δ A (corr A (z i)) (corr A (z j))| ≤
      152 * ((3+2*b^2)*Real.log (2/δ)) * (C^Fintype.card V)^4 *
        Real.sqrt (edgeHessian δ F d i * edgeHessian δ F d j) := by
  have hu := h.pair_log hd hc ha hf hA hne
  have hv := polarized_bound hd (h.pure hd hc ha hf i) (h.pure hd hc ha hf j)
  have he := (abs_add_le _ _).trans (add_le_add hu hv)
  rw [mul_mul_mul_comm ((C^Fintype.card V)^4) (edgeHessian δ F d i),
    ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at he
  refine he.trans ?_
  have hu' := mul_le_mul_of_nonneg_right (logSize_budget hd hd' A hb)
    (show 0 ≤ (C^Fintype.card V)^4 *
      Real.sqrt (edgeHessian δ F d i * edgeHessian δ F d j) by positivity)
  linarith only [hu']

end Words
end Entangled.ContinuousGrid.Column
