module

public import Entangled.PlaneIdentity
public import Entangled.PlaneScaleMotion

/-!
# Signed residuals against the nonnegative weight-error budget

An upper bound by the nonnegative error suffices. The signed residual
only needs to be integrable in the product of the time and spatial
variables. No Fubini assumption on the majorant is used.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Transport.Model
open MeasureTheory Set Finset
open scoped ENNReal

variable {V D : Type} [Fintype V] [DecidableEq V]
    (T : Model V D) {a b : ℝ} {B : ℝ≥0∞}

theorem integral_residual_le (ha : 0 < a) (F : ℝ × Space V → ℝ)
    (hi : Integrable F ((volume.restrict (Ioc a b)).prod volume))
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂volume,
      F (t,x) ≤ T.excess t x * shiftDensity T.β x.2 / t)
    (hB : (∫⁻ t in Ioc a b, (∫⁻ x, ENNReal.ofReal (T.excess t x * shiftDensity T.β x.2)) *
      ENNReal.ofReal t⁻¹) ≤ B) (hfin : B < ∞) :
    (∫ p, F p ∂(volume.restrict (Ioc a b)).prod volume) ≤ B.toReal := by
  refine (integral_mono hi hi.pos_part (fun p => le_max_left (F p) 0)).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p => max (F p) 0) (ae_of_all _ fun _ => le_max_right _ _)
    hi.pos_part.aestronglyMeasurable]
  refine ENNReal.toReal_mono hfin.ne ((lintegral_prod_le _).trans (le_trans ?_ hB))
  refine lintegral_mono_ae ?_
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with t hs ht
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hs] with x hx
  rw [← ENNReal.ofReal_mul' (inv_nonneg.mpr (ha.trans ht.1).le), ← div_eq_mul_inv]
  by_cases hf : 0 ≤ F (t,x)
  · rw [max_eq_left hf]
    exact ENNReal.ofReal_le_ofReal hx
  rw [max_eq_right (not_le.mp hf).le, ENNReal.ofReal_zero]
  exact bot_le

end Entangled.ContinuousGrid.Transport.Model
