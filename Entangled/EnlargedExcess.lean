module

public import Entangled.EnlargedWeak
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The logarithmic budget of a clipped cone maximum

Integrate the weak estimate down to the positive clipping threshold.
Both the single endpoint and the second application to the excess
above that threshold in §6.1 use the same one-dimensional bound.
-/

@[expose] public noncomputable section
namespace Entangled.Heat
open MeasureTheory Set Real
open scoped ENNReal

theorem excess_of_weak {X : Type} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} {a L : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hL : 0 ≤ L)
    (hm : Measurable w) (hb : ∀ x, w x ∈ Icc a 1)
    (hw : ∀ u : ℝ, a < u → μ {x | u < w x} ≤ ENNReal.ofReal (L/u)) :
    Integrable (fun x => w x - a) μ ∧ (∫ x, w x - a ∂μ) ≤ L * log (1/a) := by
  let f (x : X) := w x - a
  let F (u : ℝ) := L * (u+a)⁻¹
  have hn : 0 ≤ᵐ[μ] f := ae_of_all _ fun x => sub_nonneg.mpr (hb x).1
  have hmf : Measurable f := hm.sub_const _
  have hI : IntegrableOn F (Ioc 0 (1-a)) := by
    have hc : ContinuousOn F (Icc 0 (1-a)) := by
      intro u hu
      have h : 0 < u+a := add_pos_of_nonneg_of_pos hu.1 ha
      unfold F
      fun_prop (disch := positivity)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF : (∫ u in Ioc 0 (1-a), F u) = L * log (1/a) := by
    unfold F
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr ha'), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun v => v⁻¹) a, zero_add, sub_add_cancel,
      integral_inv (by rw [uIcc_of_le ha']; exact fun h => (not_le_of_gt ha) h.1)]
  have he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (L * log (1/a)) := by
    rw [lintegral_eq_lintegral_meas_lt μ hn hmf.aemeasurable, ← hF,
      ofReal_integral_eq_lintegral_ofReal hI]
    · have hset : Ioc 0 (1-a) = Iic (1-a) ∩ Ioi 0 := by rw [inter_comm, Ioi_inter_Iic]
      rw [hset, ← setLIntegral_indicator measurableSet_Iic]
      refine setLIntegral_mono' measurableSet_Ioi ?_
      intro u hu
      by_cases h : u ≤ 1-a
      · rw [indicator_of_mem (mem_Iic.mpr h)]
        have hwt : {x | u < f x} = {x | u+a < w x} := by
          ext x
          exact lt_sub_iff_add_lt
        rw [hwt]
        exact hw _ (lt_add_of_pos_left _ hu)
      · have hz : {x | u < f x} = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          exact h (le_trans (show u < w x - a from hx).le (sub_le_sub_right (hb x).2 a))
        rw [hz, measure_empty]
        exact bot_le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg hL (inv_nonneg.mpr (add_nonneg hu.1.le ha.le))
  have hi : Integrable f μ := by
    refine ⟨hmf.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞
    refine lt_of_eq_of_lt ?_ (he.trans_lt ENNReal.ofReal_lt_top)
    refine lintegral_congr_ae (hn.mono fun x hx => ?_)
    dsimp only
    rw [← ofReal_norm, Real.norm_of_nonneg hx]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL
    (log_nonneg ((one_le_div ha).mpr ha')))).mp he⟩

/-- It suffices that every level above the cutoff has a witnessing
convolution. No measurable choice of centre or scale is required. -/
theorem enlarged_excess {w f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hm : Measurable w) (hb : ∀ x, w x ∈ Icc a 1)
    (hf : Integrable f) (hn : ∀ y, 0 ≤ f y)
    (hw : ∀ x u : ℝ, a < u → u < w x → ∃ t p : ℝ, 0 < t ∧ dist x p ≤ t ∧
      u < ∫ y, enlarged t (y-p) * f y) :
    Integrable (fun x => w x - a) ∧ (∫ x, w x - a) ≤ 80 * (∫ y, f y) * log (1/a) := by
  apply excess_of_weak ha ha' (mul_nonneg (by norm_num) (integral_nonneg hn)) hm hb
  intro u hu
  exact enlarged_weak hf hn (ha.trans hu) _ (fun x hx => hw x u hu hx)

end Entangled.Heat
