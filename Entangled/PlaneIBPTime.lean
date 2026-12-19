module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time integration for the heat identity

We apply the fundamental theorem of calculus on finite intervals along
almost every trajectory before spatial integration. To interchange the
exceptional sets, we recover the derivative as a limit of a measurable
sequence of difference quotients. The map can be merely measurable in
space, and the proposed derivative may be only a.e. measurable jointly.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Filter
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {a b : ℝ}

/-- The integrated fundamental theorem for the time derivative. -/
theorem integral_derivative_time (hab : a ≤ b) (F H : ℝ → X → ℝ)
    (ha : Integrable (F a) μ) (hb : Integrable (F b) μ)
    (hH : Integrable (Function.uncurry H) ((volume.restrict (Ioc a b)).prod μ))
    (hac : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => F t x) a b)
    (hder : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume.restrict (Ioc a b),
      HasDerivAt (fun s => F s x) (H t x) t) :
    (∫ p, H p.1 p.2 ∂(volume.restrict (Ioc a b)).prod μ) =
      (∫ x, F b x ∂μ) - ∫ x, F a x ∂μ := by
  rw [← integral_sub hb ha, integral_prod_symm (fun p : ℝ × X => H p.1 p.2) hH]
  refine integral_congr_ae ?_
  filter_upwards [hac, hder] with x hx hd
  have hc := hx.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab] at hc
  exact (integral_congr_ae (hd.mono fun _ ht => ht.deriv.symm)).trans hc

/-- A fixed sequence of steps suffices at each differentiability point. -/
private theorem derivative_representative (F : ℝ → X → ℝ)
    (hF : Measurable (Function.uncurry F)) :
    ∃ D : ℝ × X → ℝ, Measurable D ∧
      ∀ (t : ℝ) (x : X) (c : ℝ), HasDerivAt (fun s => F s x) c t → D (t,x) = c := by
  let r (n : ℕ) := 1 / ((n:ℝ) + 1)
  have hr : Tendsto r atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by
        change 1 / ((n:ℝ) + 1) ≠ 0
        positivity⟩
  let Q (n : ℕ) (p : ℝ × X) := (r n)⁻¹ • (F (p.1 + r n) p.2 - F p.1 p.2)
  have hm (n : ℕ) : StronglyMeasurable (Q n) := by
    have hu : Measurable (fun p : ℝ × X => F (p.1 + r n) p.2) :=
      hF.comp ((measurable_fst.add_const (r n)).prodMk measurable_snd)
    exact ((show Measurable (fun _ : ℝ × X => (r n)⁻¹) from measurable_const).smul (hu.sub hF)).stronglyMeasurable
  refine ⟨fun p => limUnder atTop (Q · p),
    (StronglyMeasurable.limUnder hm).measurable, ?_⟩
  exact fun t x c hc => (hc.tendsto_slope_zero.comp hr).limUnder_eq

/-- Swap the exceptional sets in an a.e. time-derivative formula. -/
theorem derivative_time_swap (hab : a ≤ b) (F H : ℝ → X → ℝ)
    (hH : AEMeasurable (Function.uncurry H) ((volume.restrict (Ioc a b)).prod μ))
    (hac : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => F t x) a b)
    (hF : Measurable (Function.uncurry F))
    (hder : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂μ,
      HasDerivAt (fun s => F s x) (H t x) t) :
    ∀ᵐ x ∂μ, ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt (fun s => F s x) (H t x) t := by
  obtain ⟨D, hm, hd⟩ := derivative_representative F hF
  have he : D =ᵐ[(volume.restrict (Ioc a b)).prod μ] Function.uncurry H := by
    refine Filter.EventuallyEq.trans ?_ hH.ae_eq_mk.symm
    rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hm hH.measurable_mk)]
    filter_upwards [hder, Measure.ae_ae_of_ae_prod hH.ae_eq_mk] with t ht hu
    filter_upwards [ht, hu] with x hx hv
    exact (hd t x _ hx).trans hv
  have he' : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume.restrict (Ioc a b), D (t,x) = H t x :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  filter_upwards [hac, he'] with x hx hd'
  filter_upwards [ae_restrict_of_ae hx.ae_differentiableAt, ae_restrict_mem measurableSet_Ioc,
    hd'] with t ht hu heq
  have hc := (ht (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hu)).hasDerivAt
  exact hc.congr_deriv ((hd t x _ hc).symm.trans heq)

/-- Time transfer with the null sets in the order in which the
cone differentiability and the plane integration by parts supply them. -/
theorem integral_derivative_time_ae (hab : a ≤ b) (F H : ℝ → X → ℝ)
    (ha : Integrable (F a) μ) (hb : Integrable (F b) μ)
    (hH : Integrable (Function.uncurry H) ((volume.restrict (Ioc a b)).prod μ))
    (hac : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => F t x) a b)
    (hF : Measurable (Function.uncurry F))
    (hder : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂μ,
      HasDerivAt (fun s => F s x) (H t x) t) :
    (∫ p, H p.1 p.2 ∂(volume.restrict (Ioc a b)).prod μ) =
      (∫ x, F b x ∂μ) - ∫ x, F a x ∂μ :=
  integral_derivative_time hab F H ha hb hH hac
    (derivative_time_swap hab F H hH.aemeasurable hac hF hder)


variable [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]

/-- It suffices to have continuity jointly at positive scales. Values
outside the region of positive time play no role. -/
theorem integral_derivative_time_pos (ha : 0 < a) (hab : a ≤ b) (F H : ℝ → X → ℝ)
    (hia : Integrable (F a) μ) (hib : Integrable (F b) μ)
    (hH : Integrable (Function.uncurry H) ((volume.restrict (Ioc a b)).prod μ))
    (hac : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => F t x) a b)
    (hF : ContinuousOn (Function.uncurry F) {p : ℝ × X | 0 < p.1})
    (hder : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂μ,
      HasDerivAt (fun s => F s x) (H t x) t) :
    (∫ p, H p.1 p.2 ∂(volume.restrict (Ioc a b)).prod μ) =
      (∫ x, F b x ∂μ) - ∫ x, F a x ∂μ := by
  classical
  let U := {p : ℝ × X | 0 < p.1}
  let T := U.piecewise (Function.uncurry F) (fun _ => 0)
  let f (t : ℝ) (x : X) := T (t,x)
  have he (t : ℝ) (ht : 0 < t) : f t = F t := by
    funext x
    exact U.piecewise_eq_of_mem (Function.uncurry F) (fun _ => 0) (show (t,x) ∈ U from ht)
  rw [← he b (ha.trans_le hab), ← he a ha]
  refine integral_derivative_time_ae hab f H (by rwa [he a ha])
    (by rwa [he b (ha.trans_le hab)]) hH ?_ ?_ ?_
  · filter_upwards [hac] with x hx
    refine hx.congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact congrFun (he t (ha.trans_le ht.1)).symm x
  · have hm : MeasurableSet U := measurableSet_lt measurable_const measurable_fst
    exact hF.measurable_piecewise continuousOn_const hm
  · filter_upwards [hder, ae_restrict_mem measurableSet_Ioc] with t ht hu
    filter_upwards [ht] with x hx
    apply hx.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (ha.trans hu.1)] with s hs
    exact congrFun (he s hs) x

end Entangled.ContinuousGrid
