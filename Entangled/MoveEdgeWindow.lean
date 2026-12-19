module

public import Entangled.MoveEdgeBudget
public import Entangled.WindowTriangle

/-!
# The chosen cutoff in the endpoint estimate

The least-area edge and cutoff are those of the finite-window reduction.
The constant below is uniform in both the least-area edge and the edge
tested. Its dependence on the linear forms is through edge Jacobians.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Finset
open scoped ENNReal

variable {V E : Type} [Fintype E] {G : Graph V E} {L : Forms V}
    {P : Set V} {n m : ℕ}

/-- A common finite constant for the squared norm estimate in §4.3. -/
def allEdgeBudget (G : Graph V E) (L : Forms V) : ℝ≥0∞ :=
  (∑ e, ∑ f, edgeBudget G L e f) * 80 ^ 2

theorem allEdgeBudget_finite (G : Graph V E) (L : Forms V) :
    allEdgeBudget G L < ∞ := by
  apply ENNReal.mul_lt_top _ (by finiteness)
  exact ENNReal.sum_lt_top.mpr fun e _ =>
    ENNReal.sum_lt_top.mpr fun f _ => edgeBudget_finite G L e f

namespace WindowData

variable [Nonempty E] (D : WindowData G P L n m)
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))

include hτ

private theorem max_pos :
    0 < Finset.univ.sup' Finset.univ_nonempty (areas n m S) := by
  have hp : 0 ≤ areas n m S D.e := by unfold areas; positivity
  have hl := hp.trans (Finset.le_sup' (s := Finset.univ) (areas n m S) (Finset.mem_univ _))
  apply lt_of_le_of_ne hl
  intro h
  have := D.cutoff.1
  rw [hτ, ← h, mul_zero, div_zero] at this
  exact lt_irrefl _ this

theorem area_cutoff_half (f : E) :
    D.τ * areas n m S f ≤ areas n m S D.e / 2 := by
  let R := Finset.univ.sup' Finset.univ_nonempty (areas n m S)
  have hp : 0 < R := D.max_pos S hτ
  have hf : areas n m S f ≤ R := Finset.le_sup' _ (Finset.mem_univ f)
  refine (mul_le_mul_of_nonneg_left hf D.cutoff.1.le).trans_eq ?_
  change D.τ = _ / (2 * R) at hτ
  rw [hτ]
  field_simp

theorem area_cutoff (f : E) :
    D.τ * areas n m S f ≤ areas n m S D.e :=
  (D.area_cutoff_half S hτ f).trans (half_le_self (by unfold areas; positivity))

theorem cutoff_half : D.τ ≤ 1/2 := by
  have hp := D.max_pos S hτ
  have he := Finset.le_sup' (areas n m S) (Finset.mem_univ D.e)
  rw [hτ, div_le_iff₀ (by positivity)]
  linarith

theorem H_ge_one : 1 ≤ D.H := by
  have ht := D.cutoff.1
  have hc : (2:ℝ) * 2 ≤ 2 / D.τ := (le_div_iff₀ ht).mpr (by linarith [D.cutoff_half S hτ])
  refine le_trans ?_ (Real.log_le_log (by positivity) hc)
  rw [Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Conversion to the precise logarithmic restricted cost used by interpolation. -/
theorem log_cost (hm : ∀ i, areas n m S D.e ≤ areas n m S i) :
    axisCost D.τ ^ 2 * ENNReal.ofReal (areas n m S D.e) =
      80 ^ 2 * ENNReal.ofReal (restrictedCost 2 (areas n m S)) := by
  have hi : Finset.univ.inf' Finset.univ_nonempty (areas n m S) = areas n m S D.e :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ D.e))
      (Finset.le_inf' _ _ (fun i _ => hm i))
  have hr : 4 * (Finset.univ.sup' Finset.univ_nonempty (areas n m S) / areas n m S D.e) =
      2 / D.τ := by rw [hτ, div_div_eq_mul_div]; ring
  have hl : 0 ≤ Real.log (2 / D.τ) := zero_le_one.trans (D.H_ge_one S hτ)
  unfold restrictedCost
  dsimp only
  rw [hi, hr, Real.rpow_two, axisCost, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by unfold areas; positivity), ENNReal.ofReal_pow hl]
  norm_num
  ring

theorem edge_cost_le (hm : ∀ i, areas n m S D.e ≤ areas n m S i) (f : E) :
    edgeBudget G L D.e f * axisCost D.τ ^ 2 * ENNReal.ofReal (areas n m S D.e) ≤
      allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)) := by
  have h : edgeBudget G L D.e f ≤ ∑ e, ∑ f, edgeBudget G L e f := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun e => ∑ j, edgeBudget G L e j)
      (fun _ _ => zero_le) (Finset.mem_univ D.e))
    exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ f)
  rw [mul_assoc, D.log_cost S hτ hm, allEdgeBudget, mul_assoc]
  exact mul_le_mul_left h _

/-- A uniform endpoint, at the exact scale and support normalization of the
graph reduction. The bound applies simultaneously to all real bounded
kernels in the block test, including the scaled exceptional edge. -/
theorem bounded_edge (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0) (hL : Transverse G L)
    (f : E) {t : ℝ} (ht : 0 < t) (y α : V → ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) :
    (∫⁻ z, let W := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
           ENNReal.ofReal (W.mass * W.edgeHS α f (W.boundedAt D.K f))) ≤
      allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)) :=
  (boundedHS_budget G L hL D.e f n hn S D.U D.unit hS D.cutoff ht y α hα
    (D.area_cutoff S hτ f) (le_refl D.K)).trans (D.edge_cost_le S hτ hm f)

end WindowData
end Entangled.ContinuousGrid
