module

public import Entangled.PlaneBalance
public import Entangled.PlaneScaleResidual

/-!
# The integrated heat inequality on a positive scale window

The only error charged to the variation budget is the excess left
after subtracting half the diagonal. The flux and the time derivative
are integrated exactly. In particular there is no derivative of a
weight error in the formula.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Transport.Model
open MeasureTheory Set Finset Filter
open scoped ENNReal

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    (T : Model V D) {a b : ℝ} {B C : ℝ≥0∞}

/-- Absolute boundary estimate before averaging the independent shift. -/
def Endpoint (t : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ u : V → ℝ, (∫⁻ z, ENNReal.ofReal |value T.L T.energy t (z,u)|) ≤ B

omit [Fintype D] in
theorem endpoint_bound (hr : T.Regularity a b) {t : ℝ} (ht : 0 < t) (hβ : 0 < T.β)
    (hB : B < ∞) (h : T.Endpoint t B) :
    Integrable (T.boundary t) ∧ (∫ x, |T.boundary t x|) ≤ B.toReal := by
  refine plane_endpoint_integral hβ (value T.L T.energy t) ?_ hB h
  have hc : Continuous (value T.L T.energy t) :=
    hr.continuous.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)
  exact hc.measurable

def ErrorBound (a b : ℝ) (C : ℝ≥0∞) : Prop :=
  (∫⁻ t in Ioc a b, (∫⁻ x, ENNReal.ofReal (T.excess t x * shiftDensity T.β x.2)) *
    ENNReal.ofReal t⁻¹) ≤ C

/-- Integrated §6.2 estimate for any model with the stated regularity,
integrability, boundary estimates and §4.3 motion budget. -/
theorem integrated_heat (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < T.β)
    (hr : T.Regularity a b) (hf : T.FiniteWindow a b)
    (hB : B < ∞) (hC : C < ∞) (h₀ : T.Endpoint a B) (h₁ : T.Endpoint b B)
    (he : T.ErrorBound a b C) :
    Column.Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ
      (2 * B.toReal + C.toReal) := by
  obtain ⟨hia,hla⟩ := T.endpoint_bound hr ha hβ hB h₀
  obtain ⟨hib,hlb⟩ := T.endpoint_bound hr (ha.trans_le hab) hβ hB h₁
  have hi := hf.div_integrable
  have hr' := T.integral_residual_le ha (fun p => T.integrand p - T.divergence p)
    (hf.heat.sub hi) (by
      filter_upwards [hr.good, ae_restrict_mem measurableSet_Ioc] with t hs ht
      exact hs.mono fun _ hx => T.residual (ha.trans ht.1) hβ hx) he hC
  rw [integral_sub hf.heat hi, T.balance ha hab hβ hr hf hia hib] at hr'
  have hl := abs_integral_le_integral_abs.trans hla
  have hu := abs_integral_le_integral_abs.trans hlb
  refine ⟨hf.heat, ?_⟩
  change (∫ p, T.integrand p ∂(volume.restrict (Ioc a b)).prod volume) ≤ _
  linarith only [hr', (abs_le.mp hl).2, (abs_le.mp hu).1]

end Entangled.ContinuousGrid.Transport.Model
