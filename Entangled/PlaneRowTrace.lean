module

public import Entangled.PlaneRowGrid

/-!
# Switched row Hessians of concrete stars

The ambient graph uses the mask divided by √2 at each vertex.
For this normalization, the factor of two in the Hessian comparison
cancels exactly. For scalar energies the signed square is Qᵣᵣ/4.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Spectral Matrix Set Real

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {n m : ℕ} {t τ B δ : ℝ} {p : V → ℝ}
    {G : Graph V E} {e : E} {U : E → Fin (m+1) × Fin (m+1) → ℂ}
    {r i : V} {P : Set V} (W : ShiftWeights G e U n t p τ B)

namespace ShiftWeights

omit [Fintype V] [DecidableEq V] in
theorem rowReference_pos (hn : 0 < n) (ht : 0 < t) (r : V) :
    ∀ j x, 0 < (W.rowReference r).mass t p j x := by
  rw [rowReference_mass]
  exact W.massAt_pos hn (rowVariance_mem r) ht

/-- Scalar form with the graph normalization. -/
theorem scalar_unit_Q (ht : 0 < t) (hr : r ∈ P) (hi : r ≠ i)
    (F : Fin (m+2) → Fin (m+2) → ℝ) :
    (W.rowReference r).Q (Reference.scalar r i F) t p r r =
      4 * ∑ y, W.μ i y * (∑ x, W.μ r x * unitShiftMask n m P t (p r) r x * F x y)^2 := by
  rw [rowReference, Reference.scalar_Q_shift n m W.multiplier _ _ hi hr
    (rowVariance_self r) (rowVariance_other hi.symm) F ht p]
  simp only [W.μ_multiplier, unitShiftMask, Nat.cast_ofNat, ← mul_div_assoc,
    div_mul_eq_mul_div, ← Finset.sum_div, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

variable [Fintype J] [DecidableEq J]

/-- Comparison with the first term on the left side of the heat
inequality, for any fixed-column block, including concatenations. -/
theorem trace_unit_Q (ht : 0 < t) (hr : r ∈ P) (hd : 0 < δ)
    {F : (V → Fin (m+2) → ℝ) → Matrix (Fin (m+2)) J ℝ}
    {w : V → J → ℝ} (hf : (W.rowReference r).TraceBlock t p r F w)
    (h : SameColumns (W.μ r) (W.massAt (rowVariance r) r) (F W.μ)
      (F (W.massAt (rowVariance r)))) :
    rowHessian δ (F W.μ) (diagonal (unitShiftMask n m P t (p r) r)) ≤
      (W.rowReference r).Q (fun X => potential δ (F X)) t p r r := by
  rw [(hf.A_Q_row hd).2, W.rowReference_mass, corr, transpose_transpose]
  have hc : 2 * (√(2:ℝ))⁻¹ ^ 2 = 1 := by rw [inv_pow, sq_sqrt (by norm_num)]; norm_num
  have H := (W.unit_switch ht hr).hessian h hd
  rw [hc, one_mul] at H
  exact H

end ShiftWeights

namespace IncidentBlock

variable [Fintype I] (A : IncidentBlock G r I)

/-- Evaluate the product matrix with an arbitrary array of masses. -/
def heatOp (K : ℝ) (X : V → Fin (m+2) → ℝ) :=
  massBlock (X r) (fun j => X (A.other j)) (A.kernel W K)

theorem heatOp_trace (K : ℝ) (hn : 0 < n) (ht : 0 < t) :
    (W.rowReference r).TraceBlock t p r (A.heatOp W K)
      ((W.rowReference r).columnZ t p A.other) :=
  (W.rowReference r).traceBlock_massBlock ht (W.rowReference_pos hn ht r)
    A.other_injective A.other_ne_row _

omit [Fintype V] [DecidableEq V] in
theorem heatOp_same (K : ℝ) :
    SameColumns (W.μ r) (W.massAt (rowVariance r) r) (A.heatOp W K W.μ)
      (A.heatOp W K (W.massAt (rowVariance r))) :=
  W.same_block A.other A.other_ne_row (A.kernel W K)

/-- The single-block case of the row variance switch in the block test. -/
theorem unit_Q [DecidableEq I] (K : ℝ) (hn : 0 < n) (ht : 0 < t) (hr : r ∈ P) (hd : 0 < δ) :
    rowHessian δ (A.op W (fun _ => 2) K) (diagonal (unitShiftMask n m P t (p r) r)) ≤
      (W.rowReference r).Q (fun X => potential δ (A.heatOp W K X)) t p r r := by
  have H := W.trace_unit_Q ht hr hd (A.heatOp_trace W K hn ht) (A.heatOp_same W K)
  rw [op, W.massAt_two]
  exact H

/-- Two blocks have the same row measure, so the estimate applies
directly to their concatenation and its off-diagonal terms. -/
theorem join_unit_Q [DecidableEq I] [Fintype J] [DecidableEq J] (C : IncidentBlock G r J)
    (K : ℝ) (hn : 0 < n) (ht : 0 < t) (hr : r ∈ P) (hd : 0 < δ) :
    rowHessian δ ((A.op W (fun _ => 2) K).fromCols (C.op W (fun _ => 2) K))
      (diagonal (unitShiftMask n m P t (p r) r)) ≤
      (W.rowReference r).Q
        (fun X => potential δ ((A.heatOp W K X).fromCols (C.heatOp W K X))) t p r r := by
  have H := W.trace_unit_Q ht hr hd
    ((A.heatOp_trace W K hn ht).join (C.heatOp_trace W K hn ht))
    ((A.heatOp_same W K).join (C.heatOp_same W K))
  rw [op, op, W.massAt_two]
  exact H

end IncidentBlock
end Entangled.ContinuousGrid
