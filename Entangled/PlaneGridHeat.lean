module

public import Entangled.PlaneFinite
public import Entangled.PlaneScaleTotal

/-!
# The heat estimate for Gaussian tables

The growth majorant is used only to justify integration. The normalizer,
the shift Jacobian and half of each diagonal are all retained in the
signed heat bound. No constant from local domination enters the answer.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport MeasureTheory Finset Filter
open scoped ENNReal Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} {D : WindowData G P L n m}
    {r : V} {β a b t A C : ℝ} {α : V → ℝ} {hα : ∀ i, α i ∈ Icc (1:ℝ) 2}
    {F : Functional V m}

variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β)

include hτ hm hn hS hL ha hab hβ


/-- Combine the admissibility, domination, endpoint and normalized
motion estimates of a single functional. -/
theorem grid_heat {B U : ℝ} (had : D.Admissible r β hα F)
    (hg : (D.model r β hα F).Growth a b)
    (hmo : D.MotionBound r β hα F A C) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hend : ∀ t, 0 < t → (D.model r β hα F).Endpoint t
      (ENNReal.ofReal B * cost G L n m S))
    (hco : totalCost G L n m S β B A C ≤ U) :
    let T := D.model r β hα F
    Column.Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ U := by
  intro T
  have hr := had.regularity hL ha hab
  have he := hmo.charge had S hτ hm hn hS hL ha b hβ hA hC
  have hc := cost_finite G L n m S
  have hr' : (8 * cost G L n m S) *
      ENNReal.ofReal (A * shiftLoss V β + Fintype.card V * C) < ∞ := by finiteness
  have hf := had.finite ha hβ hr' hr he hg
  have hu := T.integrated_heat ha hab hβ hr hf
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc) hr' (hend a ha) (hend b (ha.trans_le hab)) he
  exact ⟨hu.integrable, hu.bound.trans hco⟩

end Entangled.ContinuousGrid.WindowData
