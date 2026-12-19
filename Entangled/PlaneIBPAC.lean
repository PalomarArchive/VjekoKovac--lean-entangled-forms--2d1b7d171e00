module

public import Entangled.PlaneIBPTime
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Absolute continuity of the spatial integral

The integrability of a single boundary value and of the proposed time
derivative over the full window suffices. Applying the fundamental
theorem on every subinterval with the same left endpoint proves that
the spatial integral is a constant plus an indefinite integral of an
integrable function of time.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Filter
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {a b : ℝ}

theorem time_primitive (hab : a ≤ b) (F H : ℝ → X → ℝ)
    (hia : Integrable (F a) μ)
    (hH : Integrable (Function.uncurry H) ((volume.restrict (Ioc a b)).prod μ))
    (hac : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => F t x) a b)
    (hder : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume.restrict (Ioc a b),
      HasDerivAt (fun s => F s x) (H t x) t)
    {c : ℝ} (hc : c ∈ Icc a b) :
    Integrable (F c) μ ∧ (∫ x, F c x ∂μ) =
      (∫ t in a..c, ∫ x, H t x ∂μ) + ∫ x, F a x ∂μ := by
  have hs : Ioc a c ⊆ Ioc a b := Ioc_subset_Ioc_right hc.2
  have hi : Integrable (Function.uncurry H) ((volume.restrict (Ioc a c)).prod μ) :=
    hH.mono_measure (Measure.prod_mono (Measure.restrict_mono hs le_rfl) le_rfl)
  have he : (fun x => (∫ t in Ioc a c, H t x) + F a x) =ᵐ[μ] F c := by
    filter_upwards [hac, hder] with x hx hd
    have hu : uIcc a c ⊆ uIcc a b := by
      rw [uIcc_of_le hc.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right hc.2
    have hu' := (hx.mono hu).integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hc.1] at hu'
    have h : (∫ t in Ioc a c, H t x) = F c x - F a x :=
      (integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hs hd).mono
        fun _ ht => ht.deriv.symm)).trans hu'
    exact (eq_add_of_sub_eq h.symm).symm
  have hint : Integrable (fun x => ∫ t in Ioc a c, H t x) μ := hi.integral_prod_right
  refine ⟨(hint.add hia).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_add hint hia, intervalIntegral.integral_of_le hc.1]
  exact congrArg (· + ∫ x, F a x ∂μ) ((integral_prod_symm _ hi).symm.trans (integral_prod _ hi))

/-- The asserted local absolute continuity in §6.2 and the a.e. derivative
under the integral sign, assuming the integrability of the full derivative. -/
theorem integral_time_regular (hab : a ≤ b) (F H : ℝ → X → ℝ)
    (hia : Integrable (F a) μ)
    (hH : Integrable (Function.uncurry H) ((volume.restrict (Ioc a b)).prod μ))
    (hac : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => F t x) a b)
    (hder : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume.restrict (Ioc a b),
      HasDerivAt (fun s => F s x) (H t x) t) :
    (∀ c ∈ Icc a b, Integrable (F c) μ) ∧
    AbsolutelyContinuousOnInterval (fun t => ∫ x, F t x ∂μ) a b ∧
    (∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, H t x ∂μ) t) := by
  let G (t : ℝ) := ∫ x, H t x ∂μ
  let C := ∫ x, F a x ∂μ
  have he (c : ℝ) (hc : c ∈ Icc a b) :=
    time_primitive hab F H hia hH hac hder hc
  have hi : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hH.integral_prod_left
  have ha : a ∈ uIcc a b := by simp
  refine ⟨fun c hc => (he c hc).1, ?_, ?_⟩
  · have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) a b :=
      (LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval
    refine ((hi.absolutelyContinuousOnInterval_intervalIntegral ha).add hc).congr ?_
    rw [uIcc_of_le hab]
    exact fun c hc => (he c hc).2.symm
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Ioo]
      with t ht hu
    have ht' : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hu
    refine ((ht ht' a ha).add_const C).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with s hs
    exact (he s hs).2

end Entangled.ContinuousGrid
