module

public import Entangled.MoveEdgeStar
public import Entangled.MovePathWindow

/-!
# Row-square constants for bounded incident arms

The same geometric bound works for an individual arm and every
injectively indexed product. Concatenation adds the two row squares.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Spectral Matrix Finset

variable {V E I J : Type} [Fintype E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r : V} (A : IncidentBlock G r I) (B : IncidentBlock G r J)
    (u : Parameter V) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)

private theorem constant_le (G : Graph V E) {d : ℕ} (hd : d ≤ Fintype.card E + 1) :
    ((4:ℝ)^8)^d ≤ starCoeff G ^ 2 := by
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4^8) hd).trans ?_
  exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)

include hα in
theorem op_rowSq (x : Fin (m+2)) :
    rowSq (A.op (D.weights u) α D.K) x ≤
      (starCoeff G * Real.sqrt ((D.weights u).massAt α r x))^2 := by
  have hm := (D.weights u).massAt_nonneg hα (positiveScale_pos u.1)
  have hc := cone_massAt_total G D.e D.U n (center L u.2.2 + u.2.1)
    (positiveScale_pos u.1) D.cutoff D.unit hα
  have hi := Fintype.card_le_of_injective A.edge A.edge.injective
  rw [mul_pow, Real.sq_sqrt (hm _ _)]
  exact (massBlock_path_row (hm r) (fun i => hm (A.other i)) (fun i => hc (A.other i))
    (A.kernel_bound (D.weights u) (le_refl D.K) D.unit) x).trans
      (mul_le_mul_of_nonneg_right (constant_le G (hi.trans (Nat.le_succ _))) (hm _ _))

include hα in
theorem join_rowSq (x : Fin (m+2)) :
    rowSq ((A.op (D.weights u) α D.K).fromCols (B.op (D.weights u) α D.K)) x ≤
      (2 * (starCoeff G * Real.sqrt ((D.weights u).massAt α r x)))^2 := by
  rw [rowSq, Fintype.sum_sum_type]
  simp only [fromCols_apply_inl, fromCols_apply_inr]
  exact (add_le_add (D.op_rowSq A u hα x) (D.op_rowSq B u hα x)).trans
    (by nlinarith only [sq_nonneg (starCoeff G * Real.sqrt ((D.weights u).massAt α r x))])

theorem arm_rowSq (r i : V) (u : Parameter V) {α : V → ℝ}
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (K : Fin (m+2) → Fin (m+2) → ℝ) (hb : ∀ x y, |K x y| ≤ 1) (x : Fin (m+2)) :
    rowSq (Atom.matrixOf ((D.weights u).massAt α r) ((D.weights u).massAt α i) K) x ≤
      (starCoeff G * Real.sqrt ((D.weights u).massAt α r x))^2 := by
  let W := D.weights u
  have hm := W.massAt_nonneg hα (positiveScale_pos u.1)
  have hc : ∑ y, Real.sqrt (W.massAt α i y)^2 ≤ starCoeff G^2 := by
    simp only [Real.sq_sqrt (hm i _)]
    refine (cone_massAt_total G D.e D.U n (center L u.2.2 + u.2.1)
      (positiveScale_pos u.1) D.cutoff D.unit hα i).trans ?_
    simpa only [pow_one] using constant_le G (Nat.succ_le_succ (Nat.zero_le _))
  rw [mul_pow]
  refine rowSq_from_mass _ (fun x => Real.sqrt (W.massAt α r x)) _ hc (fun a b => ?_) x
  rw [Atom.matrixOf, Matrix.of_apply, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _) (hb a b))
    (Real.sqrt_nonneg _)

end Entangled.ContinuousGrid.WindowData
