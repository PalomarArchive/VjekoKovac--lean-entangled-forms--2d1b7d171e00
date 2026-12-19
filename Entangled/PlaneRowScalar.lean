module

public import Entangled.PlaneRowModel
public import Entangled.PlaneRowWindow
public import Entangled.PlaneColumnScalar

/-!
# Scalar heat budget in the original graph law

The scalar heat combination equals half the row Hessian. The unit
mask introduces a second factor of one half when the row is squared.
The resulting bound is exactly half the transported heat budget.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Finset Transport Column
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β A : ℝ} {r i : V}

def basePoint (L : Forms V) (u : Parameter V) : State V :=
  (positiveScale u.1, center L u.2.2 + u.2.1)

omit [Fintype V] in
theorem data_multiplier (u : Parameter V) (j : V) (x : Fin (m+2)) :
    (D.data (basePoint L u)).2 j x / (D.data (basePoint L u)).1 =
      (D.weights u).multiplier j x := by
  let W := D.weights u
  change (if j = G.left D.e then W.left x else if j = G.right D.e then W.right x
    else W.mass) / W.mass = W.multiplier j x
  by_cases hj : j = G.left D.e
  · subst j
    simp [ShiftWeights.multiplier, G.distinct D.e]
  by_cases hk : j = G.right D.e
  · subst j
    simp [ShiftWeights.multiplier, hj]
  simp [ShiftWeights.multiplier, hj, hk, div_self W.mass_pos.ne']

omit [Fintype V] in
theorem model_row_reference (r : V) (β : ℝ) (F : Functional V m) (u : Parameter V) :
    (D.model r β (rowVariance_mem r) F).R (basePoint L u) =
      (D.weights u).rowReference r := by
  unfold model WeightData.reference ShiftWeights.rowReference
  exact congrArg (fun γ => Reference.grid n m γ (rowVariance r)
    (fun j => zero_lt_one.trans_le (rowVariance_mem r j).1))
    (funext fun j => funext (D.data_multiplier u j))

omit [Fintype V] in
theorem originalQ_switch (r : V) (β : ℝ) (F : Functional V m) (u : Parameter V) :
    D.originalQ r (rowVariance_mem r) F β u r r =
      D.switchedQ r (fun x => F (D.data (basePoint L x))) u := by
  change ((D.model r β (rowVariance_mem r) F).R (basePoint L u)).Q _ _ _ _ _ = _
  rw [D.model_row_reference]
  rfl

theorem switched_diagonal (r : V) (F : Functional V m) (ha : 0 < a) (hβ : 0 < β)
    (h : Diagonal (scaledBase V a b)
      (fun x => (D.model r β (rowVariance_mem r) F).weightedQ x r r) A) :
    Diagonal (D.law a b β) (D.switchedQ r (fun x => F (D.data (basePoint L x)))) A := by
  have hh := D.diagonal_law r (rowVariance_mem r) F ha hβ r h
  simp_rw [D.originalQ_switch] at hh
  exact hh

/-- Scalar specialization of the integrated heat estimate in the
original graph coordinates, at row variance one in the hypothesis. -/
theorem scalar_row_budget (ha : 0 < a) (hβ : 0 < β) (hr : r ∈ P) (hi : r ≠ i)
    (K : Fin (m+2) → Fin (m+2) → ℝ)
    (h : let T := D.model r β (rowVariance_mem r) (fun _ => Reference.scalar r i K)
         Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ A) :
    (∫⁻ u, ENNReal.ofReal (∑ y, (D.graph u).μ i y *
        (∑ x, (D.graph u).μ r x * (D.graph u).σ r x * K x y)^2) ∂D.law a b β) ≤
      ENNReal.ofReal (A/2) := by
  let F : Functional V m := fun _ => Reference.scalar r i K
  let w := (D.model r β (rowVariance_mem r) F).vel
  let H (u : Parameter V) := Column.heat r w (D.originalQ r (rowVariance_mem r) F β u)
  have hu := D.budget_law r (rowVariance_mem r) F ha hβ h
  have hs (u : Parameter V) : 0 ≤ H u ∧
      D.switchedQ r (fun _ => Reference.scalar r i K) u = 2 * H u := by
    let R := (D.weights u).rowReference r
    let t := positiveScale u.1
    let p := center L u.2.2 + u.2.1
    have hm : 0 ≤ Column.heat r w (R.Q (Reference.scalar r i K) t p) := by
      rw [R.scalar_heat hi]
      refine sum_nonneg fun y _ => mul_nonneg ?_ (sq_nonneg _)
      rw [show R.mass t p = _ from (D.weights u).rowReference_mass r]
      exact (D.weights u).massAt_nonneg (rowVariance_mem r) (positiveScale_pos _) _ _
    have he : H u = Column.heat r w (R.Q (Reference.scalar r i K) t p) := by
      change Column.heat r w (((D.model r β (rowVariance_mem r) F).R
        (basePoint L u)).Q _ _ _) = _
      rw [D.model_row_reference]
      rfl
    rw [he]
    refine ⟨hm, ?_⟩
    change R.Q (Reference.scalar r i K) t p r r = _
    rw [R.scalar_heat hi, R.scalar_Q_row hi]
  have hq : Diagonal (D.law a b β)
      (D.switchedQ r (fun _ => Reference.scalar r i K)) (2*A) := by
    rw [show D.switchedQ r (fun _ => Reference.scalar r i K) = fun u => 2 * H u from
      funext fun u => (hs u).2]
    refine ⟨ae_of_all _ fun u => mul_nonneg zero_le_two (hs u).1, hu.integrable.const_mul _, ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hu.bound zero_le_two
  exact (D.scalar_row_test hr hi (fun _ => K) hq).trans_eq (congrArg ENNReal.ofReal (by ring))

end Entangled.ContinuousGrid.WindowData
