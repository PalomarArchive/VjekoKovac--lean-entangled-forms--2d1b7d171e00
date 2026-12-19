module

public import Entangled.PlaneScale
public import Entangled.Common

/-!
# Recovering the shift average from the bounds uniform in the shift

The centre integral is taken before the shift integral. For an upper bound
of a nonnegative integral this ordering does not require the integrand to
be measurable. For a signed endpoint we impose measurability and control
the absolute integral, giving genuine Bochner integrability as well.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Real Finset
open scoped ENNReal

variable {V : Type} [Fintype V] {β a b : ℝ}

def shiftLoss (V : Type) [Fintype V] (β : ℝ) :=
  1 + Fintype.card V * (√β * √2)

theorem shiftLoss_bound (hβ : 0 < β) :
    shiftLoss V β ≤ (1 + Fintype.card V) * (1 + β) :=
  shiftForce_cost (V := V) hβ

theorem shiftForce_measurable : Measurable (shiftForce (V := V)) := by
  unfold shiftForce
  fun_prop

theorem plane_weight_lintegral (F : Plane × (V → ℝ) → ℝ) (d : (V → ℝ) → ℝ)
    (hd : Measurable d) (hd₀ : ∀ u, 0 ≤ d u) (B : ℝ≥0∞)
    (h : ∀ u, (∫⁻ z, ENNReal.ofReal (F (z,u))) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (F x * d x.2)) ≤ B * (∫⁻ u, ENNReal.ofReal (d u)) := by
  rw [Measure.volume_eq_prod, ← lintegral_prod_swap, ← lintegral_const_mul _ hd.ennreal_ofReal]
  refine (lintegral_prod_le _).trans (lintegral_mono fun u => ?_)
  simp only [Prod.swap_prod_mk, ENNReal.ofReal_mul' (hd₀ u)]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left (h _) _

theorem plane_endpoint_lintegral (hβ : 0 < β) (F : Plane × (V → ℝ) → ℝ) (B : ℝ≥0∞)
    (h : ∀ u, (∫⁻ z, ENNReal.ofReal (F (z,u))) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (F x * shiftDensity β x.2)) ≤ B := by
  simpa only [shiftDensity_lintegral hβ, mul_one] using plane_weight_lintegral F _
    (shiftDensity_measurable β) (fun u => (shiftDensity_pos hβ u).le) B h

theorem plane_force_lintegral (hβ : 0 < β) (F : Plane × (V → ℝ) → ℝ) (B : ℝ≥0∞)
    (h : ∀ u, (∫⁻ z, ENNReal.ofReal (F (z,u))) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (F x * (shiftForce x.2 * shiftDensity β x.2))) ≤
      B * ENNReal.ofReal (shiftLoss V β) :=
  (plane_weight_lintegral F _ (shiftForce_measurable.mul (shiftDensity_measurable β))
    (fun u => mul_nonneg (shiftForce_nonneg u) (shiftDensity_pos hβ u).le) B h).trans
      (mul_le_mul_right (shiftForce_lintegral hβ) B)

theorem plane_force_window (ha : 0 < a) (b : ℝ) (hβ : 0 < β)
    (F : ℝ → Plane × (V → ℝ) → ℝ) (B : ℝ≥0∞)
    (h : (∫⁻ t in Ioi (0:ℝ), (⨆ u : V → ℝ, ∫⁻ z, ENNReal.ofReal (F t (z,u))) *
      ENNReal.ofReal t⁻¹) ≤ B) :
    (∫⁻ t in Ioc a b, (∫⁻ x, ENNReal.ofReal (F t x * (shiftForce x.2 * shiftDensity β x.2))) *
      ENNReal.ofReal t⁻¹) ≤ B * ENNReal.ofReal (shiftLoss V β) := by
  refine le_trans ?_ (mul_le_mul_left h _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioi_self.trans
    (Ioi_subset_Ioi ha.le)) le_rfl) fun t => ?_
  rw [mul_right_comm _ (ENNReal.ofReal t⁻¹) (ENNReal.ofReal (shiftLoss V β))]
  exact mul_le_mul_left (plane_force_lintegral hβ (F t) _ (fun u => le_iSup_of_le u le_rfl)) _

theorem plane_endpoint_integral (hβ : 0 < β) (F : Plane × (V → ℝ) → ℝ)
    (hF : Measurable F) {B : ℝ≥0∞} (hb : B < ∞)
    (h : ∀ u, (∫⁻ z, ENNReal.ofReal |F (z,u)|) ≤ B) :
    Integrable (fun x => F x * shiftDensity β x.2) ∧
    (∫ x, |F x * shiftDensity β x.2|) ≤ B.toReal := by
  have hw : Measurable (fun x => F x * shiftDensity β x.2) :=
    hF.mul ((shiftDensity_measurable β).comp measurable_snd)
  have he : (∫⁻ x, ENNReal.ofReal |F x * shiftDensity β x.2|) ≤ B := by
    simp_rw [abs_mul, abs_of_pos (shiftDensity_pos hβ _)]
    exact plane_endpoint_lintegral hβ (fun x => |F x|) _ h
  constructor
  · refine ⟨hw.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using he.trans_lt hb
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hw.norm.aestronglyMeasurable (μ := volume))]
    exact ENNReal.toReal_mono hb.ne he

theorem plane_force_integral (hβ : 0 < β) (F : Plane × (V → ℝ) → ℝ)
    (hF : Measurable F) (hF₀ : ∀ x, 0 ≤ F x) {B : ℝ≥0∞} (hb : B < ∞)
    (h : ∀ u, (∫⁻ z, ENNReal.ofReal (F (z,u))) ≤ B) :
    Integrable (fun x => F x * (shiftForce x.2 * shiftDensity β x.2)) ∧
    (∫ x, F x * (shiftForce x.2 * shiftDensity β x.2)) ≤ B.toReal * shiftLoss V β := by
  have hw : Measurable (fun x => F x * (shiftForce x.2 * shiftDensity β x.2)) :=
    hF.mul ((shiftForce_measurable.mul (shiftDensity_measurable β)).comp measurable_snd)
  have hn (x) : 0 ≤ F x * (shiftForce x.2 * shiftDensity β x.2) :=
    mul_nonneg (hF₀ x) (mul_nonneg (shiftForce_nonneg _) (shiftDensity_pos hβ _).le)
  have he := plane_force_lintegral hβ F _ h
  have hfin := ENNReal.mul_lt_top hb (ENNReal.ofReal_lt_top (r := shiftLoss V β))
  constructor
  · refine ⟨hw.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact he.trans_lt hfin
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hw.aestronglyMeasurable]
    exact (ENNReal.toReal_mono hfin.ne he).trans_eq (by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ shiftLoss V β by
        unfold shiftLoss; positivity)])

end Entangled.ContinuousGrid
