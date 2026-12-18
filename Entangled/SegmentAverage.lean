module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrating along linear contractions

A smooth function with bounded derivatives can be averaged along a
continuous family of linear contractions on the unit interval. The local
bound for each derivative uses only the values along the specified path.
The induction follows the currying argument of Mathlib's
`iteratedFDeriv_tsum` in `Analysis/Calculus/SmoothSeries.lean`.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def segmentAverage (A : ℝ → E →L[ℝ] E) (f : E → F) (x : E) :=
  ∫ t in Ioc (0:ℝ) 1, f (A t x)

variable {A : ℝ → E →L[ℝ] E} {f : E → F}

private theorem segment_continuous (hA : Continuous A) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : E) :
    Continuous (fun t => iteratedFDeriv ℝ n (f ∘ A t) x) := by
  have hn : (n : ℕ∞ω) ≤ ∞ := by simp
  simp_rw [fun t => (A t).iteratedFDeriv_comp_right hf x hn]
  let L := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin n => E) (fun _ : Fin n => E) F
  have hL : Continuous (fun t => L (fun _ => A t)) :=
    L.cont.comp (continuous_pi fun _ => hA)
  exact hL.clm_apply ((hf.continuous_iteratedFDeriv hn).comp (hA.clm_apply continuous_const))

private theorem segment_bound (hn : ∀ t ∈ Ioc (0:ℝ) 1, ‖A t‖ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : E) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖iteratedFDeriv ℝ n (f ∘ A t) x‖ ≤ ‖iteratedFDeriv ℝ n f (A t x)‖ := by
  rw [(A t).iteratedFDeriv_comp_right hf x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun _ _ => hn t ht))

private theorem deriv_segment_integral (hA : Continuous A)
    (hn : ∀ t ∈ Ioc (0:ℝ) 1, ‖A t‖ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (n : ℕ) (x : E) :
    HasFDerivAt (fun z => ∫ t in Ioc (0:ℝ) 1, iteratedFDeriv ℝ n (f ∘ A t) z)
      (∫ t in Ioc (0:ℝ) 1, fderiv ℝ (iteratedFDeriv ℝ n (f ∘ A t)) x) x := by
  obtain ⟨C,hC⟩ := hb (n+1)
  have hc : Continuous (fun t => fderiv ℝ (iteratedFDeriv ℝ n (f ∘ A t)) x) := by
    simp_rw [fderiv_iteratedFDeriv, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).continuous.comp
      (segment_continuous hA hf (n+1) x)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z t => iteratedFDeriv ℝ n (f ∘ A t) z)
    (F' := fun z t => fderiv ℝ (iteratedFDeriv ℝ n (f ∘ A t)) z)
    (bound := fun _ => C) univ_mem
    (Eventually.of_forall fun z => (segment_continuous hA hf n z).aestronglyMeasurable)
    (segment_continuous hA hf n x).integrableOn_Ioc hc.integrableOn_Ioc.aestronglyMeasurable ?_
    (integrable_const C) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z _
    rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact (segment_bound hn hf (n+1) z t ht).trans (hC _)
  · filter_upwards with t z _
    exact ((hf.comp (A t).contDiff).differentiable_iteratedFDeriv (m := n)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) z).hasFDerivAt

theorem segmentAverage_iterated (hA : Continuous A)
    (hn : ∀ t ∈ Ioc (0:ℝ) 1, ‖A t‖ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (n : ℕ) :
    iteratedFDeriv ℝ n (segmentAverage A f) =
      fun x => ∫ t in Ioc (0:ℝ) 1, iteratedFDeriv ℝ n (f ∘ A t) x := by
  induction n with
  | zero =>
    funext x
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.integral_comp_comm
      (μ := volume.restrict (Ioc (0:ℝ) 1)) (fun t => f (A t x))).symm
  | succ n ih =>
    funext x
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih,
      (deriv_segment_integral hA hn hf hb n x).fderiv]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm
      |>.toContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
        (μ := volume.restrict (Ioc (0:ℝ) 1))
        (fun t => fderiv ℝ (iteratedFDeriv ℝ n (f ∘ A t)) x)).symm

theorem segmentAverage_smooth (hA : Continuous A)
    (hn : ∀ t ∈ Ioc (0:ℝ) 1, ‖A t‖ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ContDiff ℝ ∞ (segmentAverage A f) := by
  have hd (n : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ n (segmentAverage A f)) := by
    rw [segmentAverage_iterated hA hn hf hb]
    exact fun x => (deriv_segment_integral hA hn hf hb n x).differentiableAt
  exact contDiff_iff_continuous_differentiable.mpr
    ⟨fun n _ => (hd n).continuous, fun n _ => hd n⟩

theorem segmentAverage_norm (hA : Continuous A)
    (hn : ∀ t ∈ Ioc (0:ℝ) 1, ‖A t‖ ≤ 1) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    (n : ℕ) (x : E) {C : ℝ} (hc : ∀ t ∈ Ioc (0:ℝ) 1, ‖iteratedFDeriv ℝ n f (A t x)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (segmentAverage A f) x‖ ≤ C := by
  rw [segmentAverage_iterated hA hn hf hb]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (C := C)
    (fun t ht => (segment_bound hn hf n x t ht).trans (hc t ht))).trans_eq ?_
  simp

end Entangled.Transfer
