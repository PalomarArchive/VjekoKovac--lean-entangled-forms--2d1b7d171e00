module

public import Entangled.MoveEdge
public import Entangled.MoveScalar

/-!
# Scalar endpoint size on the continuous grid

A star can be centred at either endpoint of an edge. The input variable
order is always the one prescribed by the graph. The estimate on both
orientations uses the same weighted Hilbert–Schmidt quantity.
-/
@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Finset
open scoped ENNReal

variable {V E : Type} [Fintype E] {G : Graph V E} {e : E}
    {n m : ℕ} {t τ : ℝ} {p : V → ℝ} {α : V → ℝ}
    {U : E → Fin (m+1) × Fin (m+1) → ℂ}

namespace ShiftWeights

variable {B : ℝ} (W : ShiftWeights G e U n t p τ B)

/-- A single-edge potential, with the input transposed precisely when the
right endpoint of the stored edge serves as the row. -/
def scalarEdge (α : V → ℝ) (f : E) (rev : Bool) (K : Fin (m+2) → Fin (m+2) → ℝ) : ℝ :=
  if rev then Reference.scalar (G.right f) (G.left f) (Function.swap K) (W.massAt α)
  else Reference.scalar (G.left f) (G.right f) K (W.massAt α)

theorem scalarEdge_nonneg (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t)
    (f : E) (rev : Bool) (K : Fin (m+2) → Fin (m+2) → ℝ) : 0 ≤ W.scalarEdge α f rev K := by
  unfold scalarEdge
  split <;> exact Reference.scalar_nonneg _ _ _ _ (W.massAt_nonneg hα ht)

theorem scalarEdge_le (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t)
    {C : ℝ} (hc : ∀ j, (∑ x, W.massAt α j x) ≤ C)
    (f : E) (rev : Bool) (K : Fin (m+2) → Fin (m+2) → ℝ) :
    W.scalarEdge α f rev K ≤ C * W.edgeHS α f K := by
  have hn := W.massAt_nonneg hα ht
  have hhs : 0 ≤ W.edgeHS α f K := by
    rw [W.edgeHS_eq hα ht]
    exact sum_nonneg fun x _ => mul_nonneg (hn _ _) (sum_nonneg fun y _ =>
      mul_nonneg (hn _ _) (sq_nonneg _))
  unfold scalarEdge
  split
  · refine (Reference.scalar_size _ _ _ _ hn).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc (G.right f)) hhs)
    refine le_of_eq (congrArg (_ * ·) ?_)
    rw [W.edgeHS_eq hα ht, Finset.sum_comm]
    simp only [Finset.mul_sum, Function.swap, mul_left_comm, mul_comm]
  · refine (Reference.scalar_size _ _ _ _ hn).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc (G.left f)) hhs)
    refine le_of_eq (congrArg (_ * ·) ?_)
    rw [W.edgeHS_eq hα ht]
    simp only [Finset.mul_sum, mul_assoc]

end ShiftWeights

/-- Uniform in the variance parameters and the centres. -/
theorem cone_scalar_edge (G : Graph V E) (e : E)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ) (p : V → ℝ)
    (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (f : E) (rev : Bool)
    (K : Fin (m+2) → Fin (m+2) → ℝ) :
    let W := coneWeights G e U n p ht hτ hU
    W.mass * W.scalarEdge α f rev K ≤ 4^8 * (W.mass * W.edgeHS α f K) := by
  intro W
  rw [mul_left_comm ((4:ℝ)^8)]
  exact mul_le_mul_of_nonneg_left (W.scalarEdge_le hα ht
    (cone_massAt_total G e U n p ht hτ hU hα) f rev K) W.mass_pos.le

end Entangled.ContinuousGrid
