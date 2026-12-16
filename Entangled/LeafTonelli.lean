module

public import Entangled.LeafEnergy

@[expose] public section

/-!
# Integrating the two-leaf majorant

The shifts are in the full vertex space. They may be shared by the two
edges. Only the envelope and the majorizing sizes need joint measurability
for the upper estimate below.
-/

noncomputable section
namespace Entangled.Exponential

open MeasureTheory Set Real
open scoped ENNReal

private abbrev X := ℝ × Plane

private abbrev μ : Measure X :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

private def weight (u : X) := ENNReal.ofReal u.1⁻¹

private theorem measurable_weight : Measurable weight :=
  measurable_fst.inv.ennreal_ofReal

private theorem integrate_size {Y : Type} [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν]
    (H : Y → X → ℝ≥0∞) (hH : Measurable (Function.uncurry H))
    (C : ℝ≥0∞) (hC : ∀ v, (∫⁻ u, H v u * weight u ∂μ) ≤ C)
    (w : Y → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ T in Ioi (0 : ℝ), (∫⁻ z : Plane, ∫⁻ v, w v * H v (T,z) ∂ν) *
      ENNReal.ofReal T⁻¹) ≤ (∫⁻ v, w v ∂ν) * C := by
  let R (u : X) (v : Y) := w v * (H v u * weight u)
  have hR : Measurable (Function.uncurry R) :=
    (hw.comp measurable_snd).fun_mul
      ((hH.comp measurable_swap).fun_mul (measurable_weight.comp measurable_fst))
  have hm : Measurable (fun u => ∫⁻ v, R u v ∂ν) := hR.lintegral_prod_right
  calc
    _ = ∫⁻ u, ∫⁻ v, R u v ∂ν ∂μ := by
      rw [μ, lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr_ae (ae_of_all _ fun v => mul_assoc _ _ _)
    _ = ∫⁻ v, ∫⁻ u, R u v ∂μ ∂ν := lintegral_lintegral_swap hR.aemeasurable
    _ ≤ ∫⁻ v, w v * C ∂ν := by
      refine lintegral_mono fun v => ?_
      have hs : Measurable (H v) := hH.comp (measurable_const.prodMk measurable_id)
      unfold R
      rw [lintegral_const_mul _ (hs.fun_mul measurable_weight)]
      exact mul_le_mul_right (hC v) _
    _ = _ := lintegral_mul_const _ hw

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- From domination at every center and scale to the all-scale graph
bound. The envelope is arbitrary and the dependence on its mass is linear. -/
theorem leaf_tonelli (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (e f : E) (φ : Family V) (F : E → Plane → ℂ) (hm : ∀ i, Measurable (F i))
    (hF : ∀ i, MemLp (F i) 2 volume) (w : (V → ℝ) → ℝ≥0∞) (hw : Measurable w)
    (hloc : ∀ z T, 0 < T → absIntegral volume (localForm G L φ F z T) ≤
      ∫⁻ v, w v * (leafSize G L e (F e) v (T,z) * leafSize G L f (F f) v (T,z))) :
    continuousCost G L φ F (Ioi 0) ≤
      (∫⁻ v, w v) * (ENNReal.ofReal (4 * √(jac G L e).toReal * √(jac G L f).toReal) *
        (eLpNorm (F e) 2 volume * eLpNorm (F f) 2 volume)) := by
  let H := fun v u => leafSize G L e (F e) v u * leafSize G L f (F f) v u
  have hH : Measurable (Function.uncurry H) :=
    (leafSize_measurable G L e (F e) (hm e)).fun_mul
      (leafSize_measurable G L f (F f) (hm f))
  refine le_trans ?_ (integrate_size volume H hH _
    (leafSize_pair G L ht e f _ _ (hm e) (hm f) (hF e) (hF f)) w hw)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  exact mul_le_mul_left (lintegral_mono fun z => hloc z t ht') _

end Entangled.Exponential
