module

public import Entangled.PlaneIBPMeasurable
public import Entangled.PlaneGrowth
public import Entangled.PlaneRowModel

/-!
# Integrability of individual Hessian entries

The growth envelope bounds every entry before summing the mixed
derivatives in the heat expression. Returning to the original
measure keeps each signed integral unchanged.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData.Admissible
open MeasureTheory Set Transport

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} {D : WindowData G P L n m}
    {r : V} {β a b : ℝ} {α : V → ℝ} {hα : ∀ i, α i ∈ Icc (1:ℝ) 2}
    {F : Functional V m} (h : D.Admissible r β hα F)

include h

theorem weightedQ_integrable (ha : 0 < a) (hβ : 0 < β)
    (g : (D.model r β hα F).Growth a b) (i j : V) :
    Integrable (fun x => (D.model r β hα F).weightedQ x i j) (scaledBase V a b) := by
  let T := D.model r β hα F
  refine g.window.mono' (h.weightedQ_aesm ha b i j) ?_
  filter_upwards [scaledBase_pos ha b] with x hx
  have hd := g.dominates x.1 (point L x.1 x.2).2 hx
  have hp := shiftDensity_pos (show 0 < T.β from hβ) x.2.2
  rw [Real.norm_eq_abs, Model.weightedQ, abs_div, abs_of_pos hx, abs_mul,
    abs_of_pos hp, ← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((hd.hessian i j).trans (le_mul_of_one_le_right hd.pos (shiftForce_one _))) hp.le) hx.le

theorem originalQ_integrable (ha : 0 < a) (hβ : 0 < β)
    (g : (D.model r β hα F).Growth a b) (i j : V) :
    Integrable (fun u => D.originalQ r hα F β u i j) (D.law a b β) ∧
    (∫ u, D.originalQ r hα F β u i j ∂D.law a b β) =
      ∫ x, (D.model r β hα F).weightedQ x i j ∂scaledBase V a b :=
  scaled_transfer ha hβ D.mass_measurable (fun u => (D.weights u).mass_pos.le)
    _ _ (fun x hx => D.weightedQ_eq r hα F β x hx i j) (h.weightedQ_integrable ha hβ g i j)

end Entangled.ContinuousGrid.WindowData.Admissible
