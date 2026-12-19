module

public import Entangled.PlaneScaleBound
public import Entangled.WindowMeasure

/-!
# The original window measure in coordinates (t, z, u)

For t > 0 and β > 0 the dilation of u contributes the precise Jacobian
required by the Gaussian. Consequently the heat argument in scaled shift
coordinates and the graph argument with the original window measure use
the same measure, including the normalizer and the factor dt/t.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Transfer
open scoped ENNReal

variable {V : Type} [Fintype V] {a b β t : ℝ} {w : Parameter V → ℝ}

abbrev ScaledPoint (V : Type) := ℝ × Plane × (V → ℝ)

def toParameter (x : ScaledPoint V) : Parameter V := (x.1, x.1 • x.2.2, x.2.1)

theorem toParameter_measurable : Measurable (toParameter (V := V)) := by
  unfold toParameter
  fun_prop

theorem shifted_scaled (hβ : 0 < β) (ht : 0 < t) (f : Parameter V → ℝ≥0∞)
    (hf : Measurable f) :
    shifted (fun t y => ∫⁻ z, f (t,y,z)) β t =
      ∫⁻ x : Plane × (V → ℝ), f (toParameter (t,x)) * ENNReal.ofReal (shiftDensity β x.2) := by
  have hm : Measurable (fun x : Plane × (V → ℝ) =>
      f (toParameter (t,x)) * ENNReal.ofReal (shiftDensity β x.2)) :=
    ((hf.comp toParameter_measurable).comp (measurable_const.prodMk measurable_id)).mul
      ((shiftDensity_measurable β).comp measurable_snd).ennreal_ofReal
  rw [shifted, lintegral_density_scale hβ ht]
  conv_rhs => rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hm]
  refine lintegral_congr fun u => ?_
  dsimp only [toParameter]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

theorem window_scaled (ha : 0 < a) (b : ℝ) (hβ : 0 < β)
    (hw : Measurable w) (g : Parameter V → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ u, g u ∂windowMeasure a b β w) =
      ∫⁻ t in Ioc a b, (∫⁻ x : Plane × (V → ℝ),
        ENNReal.ofReal (w (toParameter (t,x))) * g (toParameter (t,x)) *
          ENNReal.ofReal (shiftDensity β x.2)) * ENNReal.ofReal t⁻¹ := by
  let f u := ENNReal.ofReal (w u) * g u
  have hf : Measurable f := hw.ennreal_ofReal.mul hg
  rw [← window_lintegral_reweight ha b β f hf w hw g (fun _ _ => rfl)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [shifted_scaled hβ (ha.trans ht.1) f hf]

def scaledBase (V : Type) [Fintype V] (a b : ℝ) : Measure (ScaledPoint V) :=
  (volume.restrict (Ioc a b)).prod volume

def scaledWeight (β : ℝ) (w : Parameter V → ℝ) (x : ScaledPoint V) : ℝ≥0∞ :=
  ENNReal.ofReal (w (toParameter x)) * ENNReal.ofReal (shiftDensity β x.2.2) *
    ENNReal.ofReal x.1⁻¹

theorem scaledWeight_measurable (β : ℝ) (hw : Measurable w) :
    Measurable (scaledWeight β w) :=
  (((hw.comp toParameter_measurable).ennreal_ofReal).mul
    ((shiftDensity_measurable β).comp measurable_snd.snd).ennreal_ofReal).mul
    measurable_fst.inv.ennreal_ofReal

theorem scaledWeight_finite (β : ℝ) (w : Parameter V → ℝ) (x : ScaledPoint V) :
    scaledWeight β w x < ∞ := by
  unfold scaledWeight
  finiteness

theorem scaledBase_pos (ha : 0 < a) (b : ℝ) :
    ∀ᵐ x ∂scaledBase V a b, 0 < x.1 := by
  exact Measure.quasiMeasurePreserving_fst.ae
    (show ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < t from
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ha.trans ht.1)

theorem scaled_map (ha : 0 < a) (b : ℝ) (hβ : 0 < β) (hw : Measurable w) :
    Measure.map toParameter ((scaledBase V a b).withDensity (scaledWeight β w)) =
      windowMeasure a b β w := by
  ext s hs
  let g : Parameter V → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_one.indicator hs
  have hm : Measurable (scaledWeight β w * fun z => g (toParameter z)) :=
    (scaledWeight_measurable β hw).mul (hg.comp toParameter_measurable)
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change (∫⁻ u, g u ∂Measure.map toParameter _) = ∫⁻ u, g u ∂windowMeasure a b β w
  rw [lintegral_map hg toParameter_measurable, window_scaled ha b hβ hw g hg,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (scaledWeight_measurable β hw)
      (ae_of_all _ (scaledWeight_finite β w)), scaledBase, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  dsimp only [scaledWeight, Function.comp_apply, Pi.mul_apply]
  ac_rfl

theorem scaled_integrable_iff (ha : 0 < a) (b : ℝ) (hβ : 0 < β)
    (hw : Measurable w) (hw₀ : ∀ u, 0 ≤ w u) (f : Parameter V → ℝ) (hf : Measurable f) :
    Integrable f (windowMeasure a b β w) ↔
      Integrable (fun x => w (toParameter x) * f (toParameter x) * shiftDensity β x.2.2 * x.1⁻¹)
        (scaledBase V a b) := by
  rw [← scaled_map ha b hβ hw, integrable_map_measure hf.aestronglyMeasurable
    toParameter_measurable.aemeasurable, integrable_withDensity_iff_integrable_smul'
      (scaledWeight_measurable β hw) (ae_of_all _ (scaledWeight_finite β w))]
  refine integrable_congr ?_
  filter_upwards [scaledBase_pos ha b] with x hx
  simp only [Function.comp_apply, scaledWeight, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (hw₀ _), ENNReal.toReal_ofReal (shiftDensity_pos hβ _).le, ENNReal.toReal_ofReal
    (inv_nonneg.mpr hx.le), smul_eq_mul]
  ring

theorem scaled_integral (ha : 0 < a) (b : ℝ) (hβ : 0 < β)
    (hw : Measurable w) (hw₀ : ∀ u, 0 ≤ w u) (f : Parameter V → ℝ)
    (hf : Measurable f) (hi : Integrable f (windowMeasure a b β w)) :
    (∫ u, f u ∂windowMeasure a b β w) =
      ∫ t in Ioc a b, (∫ x : Plane × (V → ℝ),
        w (toParameter (t,x)) * f (toParameter (t,x)) * shiftDensity β x.2) * t⁻¹ := by
  have hi' := (scaled_integrable_iff ha b hβ hw hw₀ f hf).mp hi
  rw [← scaled_map ha b hβ hw, integral_map toParameter_measurable.aemeasurable
    hf.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
      (scaledWeight_measurable β hw) (ae_of_all _ (scaledWeight_finite β w))]
  refine Eq.trans (integral_congr_ae (g := fun x => w (toParameter x) * f (toParameter x) *
    shiftDensity β x.2.2 * x.1⁻¹) ?_) ?_
  · filter_upwards [scaledBase_pos ha b] with x hx
    simp only [scaledWeight, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (hw₀ _), ENNReal.toReal_ofReal (shiftDensity_pos hβ _).le, ENNReal.toReal_ofReal
      (inv_nonneg.mpr hx.le), smul_eq_mul]
    ring
  · rw [scaledBase, integral_prod _ hi']
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [integral_mul_const]

end Entangled.ContinuousGrid
