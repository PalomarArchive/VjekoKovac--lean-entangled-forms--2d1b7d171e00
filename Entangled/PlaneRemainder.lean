module

public import Entangled.PlaneReindex
public import Entangled.PlaneStars
public import Entangled.PlaneScaleRare
public import Entangled.PlaneIBPRareEdge

/-!
# Single-edge remainder in the Chebyshev recovery

The normalized exceptional block is used only for the interpolation
remainder. The row estimate for the original kernel uses no inverse
power of the area cutoff.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport MeasureTheory Finset Filter Spectral Column
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r : V} {β a b δ l : ℝ} {α : V → ℝ}
variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β)

include hτ hm hn hS hL ha hab hβ

variable {I : Type} [Fintype I] [DecidableEq I]
    (rev : Bool) (F : IncidentBlock G (D.pathRow rev) I) (ho : F.mark D.e = none)

theorem tail_row (A : RareStar V (Fin (m+2))) (fit : A.Fits D rev) :
    Diagonal (D.law a b β) (D.switchedQ A.r (fun u X =>
      potential D.tailDelta (D.K⁻¹ • (D.weights u).pathOp rev X)))
        ((26 * logCoeff G L * (1+β)^2 * areas n m S D.e) * D.H^3) := by
  let B := A.specialBlock D fit
  have hd := D.tailDelta_bounds
  have hH := D.H_ge_one S hτ
  have hbudget := D.star_heat S hτ hm hn hS hL ha hab hβ (rowVariance_mem A.r)
    hd.1 hd.2 B ()
  have hrow := D.single_edge_diagonal B (rowVariance_mem A.r) hn ha hβ hd.1 hbudget A.r
  simp_rw [D.originalQ_switch, show B = A.specialBlock D fit from rfl, A.special_functional D fit] at hrow
  refine ⟨hrow.nonneg,hrow.integrable,hrow.bound.trans ?_⟩
  rw [D.cost_two_eq S hτ hm]
  have hl := D.tailDelta_log hH
  have hp := logCoeff_nonneg G L
  have hn₀ : 0 ≤ areas n m S D.e := by unfold areas; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)) zero_le_two) ?_
  exact le_of_eq (by ring)

end Entangled.ContinuousGrid.WindowData
