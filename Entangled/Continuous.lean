module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Entangled.Targets
public import Entangled.Kernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! The continuous estimates of Section 2.1 at one scale, and exhaustion by
finite intervals. No product decomposition of the Schwartz family is used. -/
noncomputable section
namespace Entangled
open MeasureTheory Set
open scoped ENNReal
variable {V E : Type} [Fintype V] [Fintype E]

def jac (G : Graph V E) (L : Forms V) (e : E) : ℝ≥0∞ :=
  ENNReal.ofReal |(LinearMap.det (edgeMap G L e))⁻¹|

def factor (G : Graph V E) (L : Forms V) (p : E → ℝ) (B : ℝ) : ℝ≥0∞ :=
  (∏ e, jac G L e ^ (1 / p e)) * (ENNReal.ofReal B * ∫⁻ v : V → ℝ, envelope v)

theorem factor_finite (G : Graph V E) (L : Forms V) (p : E → ℝ) (hp : Holder p) (B : ℝ) :
    factor G L p B < ∞ := by
  refine ENNReal.mul_lt_top (ENNReal.prod_lt_top fun e _ => ?_)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (envelope_finite V))
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr (zero_lt_one.trans (hp.interior e)).le)
    ENNReal.ofReal_ne_top

def coord (L : Forms V) (T : ℝ) (z : Plane) (v : V → ℝ) : V → ℝ :=
  center L z + T • v

omit [Fintype V] in
theorem measurable_center (L : Forms V) : Measurable (center L) :=
  Measurable.of_eval fun i => (L i).continuous_of_finiteDimensional.measurable

omit [Fintype V] in
theorem affine_edge_map (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (T : ℝ) (v : V → ℝ) (e : E) :
    (volume : Measure Plane).map (fun z => edge G e (coord L T z v)) =
      jac G L e • volume := by
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let r := edge G e (T • v)
  change Measure.map ((fun z : Plane => z + r) ∘ (edgeMap G L e)) volume = _
  rw [← Measure.map_map (show Measurable (fun z : Plane => z + r) by fun_prop) (edgeMap G L e).continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ (ht e),
    Measure.map_smul _ (by fun_prop), map_add_right_eq_self]
  rfl

omit [Fintype V] in
theorem shifted_holder (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (p : E → ℝ) (hp : Holder p) (F : E → Plane → ℂ) (hF : Inputs p F volume)
    (T : ℝ) (v : V → ℝ) :
    (∫⁻ z, ‖graphProduct G F (coord L T z v)‖ₑ) ≤
      (∏ e, jac G L e ^ (1 / p e)) * normProduct p F volume := by
  exact joint_holder volume volume (fun e z => edge G e (coord L T z v)) (jac G L)
    (fun e => (measurable_edge G e).comp ((measurable_center L).add_const _))
    (affine_edge_map G L ht T v) p hp F hF

/-- Change from the original x integral to the v integral, including the
case of non-integrable functions. -/
theorem local_change (G : Graph V E) (L : Forms V) (φ : Family V)
    (F : E → Plane → ℂ) (z : Plane) {T : ℝ} (hT : 0 < T) :
    absIntegral volume (localForm G L φ F z T) =
      absIntegral volume (fun v => graphProduct G F (coord L T z v) * φ z T v) := by
  let f (x : V → ℝ) := graphProduct G F x * φ z T (T⁻¹ • (x - center L z))
  let a := center L z
  have he : (fun v => graphProduct G F (coord L T z v) * φ z T v) =
      fun v : V → ℝ => f (a + T • v) := by
    funext v
    simp [f, a, coord, inv_smul_smul₀ hT.ne']
  rw [he]
  have hi : Integrable (localForm G L φ F z T) volume ↔
      Integrable (fun v : V → ℝ => f (a + T • v)) volume := by
    have H : MeasurePreserving (fun x => a + x) volume volume :=
      ⟨measurable_const.add measurable_id, map_add_left_eq_self volume _⟩
    change Integrable ((T ^ Fintype.card V)⁻¹ • f) volume ↔ _
    rw [integrable_smul_iff (by positivity) f,
      integrable_comp_smul_iff volume (fun x => f (a + x)) hT.ne']
    exact (H.integrable_comp_emb (MeasurableEquiv.addLeft a).measurableEmbedding).symm
  unfold absIntegral
  rw [hi]
  split
  · rw [Measure.integral_comp_smul_of_nonneg volume (fun x => f (a + x)) T (hR := hT.le),
      integral_add_left_eq_self f a]
    simp only [localForm, integral_smul, Module.finrank_pi, f]
  · rfl

theorem joint_aesm (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    {p : E → ℝ} (F : E → Plane → ℂ) (hF : Inputs p F volume) (T : ℝ) :
    AEStronglyMeasurable
      (fun u : Plane × (V → ℝ) => graphProduct G F (coord L T u.1 u.2))
      (volume.prod volume) := by
  refine Finset.aestronglyMeasurable_fun_prod _ fun e _ => ?_
  let g (u : Plane × (V → ℝ)) := edge G e (coord L T u.1 u.2)
  have hg : Measurable g :=
    (measurable_edge G e).comp (((measurable_center L).comp measurable_fst).add
      (measurable_snd.const_smul T))
  have hq : QuasiMeasurePreserving g (volume.prod volume) volume := by
    refine ⟨hg, Measure.AbsolutelyContinuous.mk ?_⟩
    intro s hs hs0
    rw [Measure.map_apply hg hs, Measure.prod_apply_symm (hg hs)]
    have he (v : V → ℝ) : volume ((fun z : Plane => (z,v)) ⁻¹' (g ⁻¹' s)) = 0 := by
      have hm : Measurable (fun z => edge G e (coord L T z v)) :=
        (measurable_edge G e).comp ((measurable_center L).add_const _)
      change volume ((fun z => edge G e (coord L T z v)) ⁻¹' s) = 0
      rw [← Measure.map_apply hm hs, affine_edge_map G L ht, Measure.smul_apply,
        hs0, smul_zero]
    simp_rw [he, lintegral_zero]
  exact ((hF e).aemeasurable.comp_quasiMeasurePreserving hq).aestronglyMeasurable

/-- The constant uses only two uniform seminorms, the graph, exponents and
the determinant factors. It is independent of the scale. -/
theorem continuous_scale (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (p : E → ℝ) (hp : Holder p) (F : E → Plane → ℂ) (hF : Inputs p F volume)
    (φ : Family V) (B : ℝ) (hc : Controlled φ (Fintype.card V + 1) B)
    (T : ℝ) (hT : 0 < T) :
    scaleCost G L φ F T ≤ factor G L p B * normProduct p F volume := by
  let g (z : Plane) (v : V → ℝ) := graphProduct G F (coord L T z v)
  let w (v : V → ℝ) := ENNReal.ofReal B * envelope v
  have hw : Measurable w := measurable_const.mul (measurable_envelope V)
  have hm := joint_aesm G L ht F hF T
  have hw' (v : V → ℝ) : w v ≠ ∞ := by
    unfold w envelope
    finiteness
  calc
    _ ≤ ∫⁻ z, ∫⁻ v, ‖g z v‖ₑ * w v := by
      apply lintegral_mono_ae
      filter_upwards [hm.prodMk_left] with z hz
      rw [local_change G L φ F z hT]
      apply (absIntegral_le (hz.mul (φ z T).continuous.measurable.aestronglyMeasurable)).trans
      refine lintegral_mono fun v => ?_
      rw [Pi.mul_apply, enorm_mul]
      exact mul_le_mul_right (envelope_bound (φ z T) B (hc 0 (by omega) 0 (by omega) z T hT)
        (hc _ le_rfl 0 (by omega) z T hT) v) _
    _ = ∫⁻ v, ∫⁻ z, ‖g z v‖ₑ * w v := by
      apply lintegral_lintegral_swap
      exact hm.enorm.mul (hw.comp measurable_snd).aemeasurable
    _ ≤ ∫⁻ v, ((∏ e, jac G L e ^ (1 / p e)) * normProduct p F volume) * w v := by
      refine lintegral_mono fun v => ?_
      rw [lintegral_mul_const' _ _ (hw' v)]
      exact mul_le_mul_left (shifted_holder G L ht p hp F hF T v) _
    _ = _ := by
      rw [lintegral_const_mul _ hw]
      unfold w factor
      rw [lintegral_const_mul _ (measurable_envelope V)]
      ac_rfl

theorem scale_mass {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ T in Ioc a b, ENNReal.ofReal T⁻¹) = ENNReal.ofReal (Real.log (b / a)) := by
  rw [← integral_inv_of_pos ha (ha.trans_le hab), intervalIntegral.integral_of_le hab]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
  · have h : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a b) :=
      continuousOn_inv₀.mono fun _ hx => (ha.trans_le hx.1).ne'
    exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact inv_nonneg.mpr (ha.trans hx.1).le

theorem continuous_truncation (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (p : E → ℝ) (hp : Holder p) (F : E → Plane → ℂ) (hF : Inputs p F volume)
    (φ : Family V) (B : ℝ) (hc : Controlled φ (Fintype.card V + 1) B)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    continuousCost G L φ F (Ioc a b) ≤ factor G L p B * normProduct p F volume *
      ENNReal.ofReal (Real.log (b / a)) := by
  rw [← scale_mass ha hab, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with T hT
  exact mul_le_mul_left (continuous_scale G L ht p hp F hF φ B hc T (ha.trans hT.1)) _

theorem continuous_exhaustion (G : Graph V E) (L : Forms V) (φ : Family V)
    (F : E → Plane → ℂ) (K : ℝ≥0∞) :
    continuousCost G L φ F (Ioi 0) ≤ K ↔
      ∀ a b : ℝ, 0 < a → a ≤ b → continuousCost G L φ F (Ioc a b) ≤ K := by
  constructor
  · intro h a b ha _
    exact (lintegral_mono_set (show Ioc a b ⊆ Ioi 0 from fun _ hx => ha.trans hx.1)).trans h
  · intro h
    let s (n : ℕ) := Ioc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)
    have hm : Monotone s := fun i j hij =>
      Ioc_subset_Ioc (inv_anti₀ (by positivity) (by gcongr)) (by gcongr)
    have hs : Ioi (0 : ℝ) = ⋃ n, s n := by
      ext t
      simp only [mem_Ioi, mem_iUnion, s, mem_Ioc]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_gt (max t⁻¹ t)
        rw [max_lt_iff] at hn
        exact ⟨n, (inv_lt_comm₀ (by positivity) ht).mpr (by linarith), by linarith⟩
      · rintro ⟨n, hn, _⟩
        exact lt_trans (by positivity) hn
    unfold continuousCost
    rw [hs, setLIntegral_iUnion_of_directed _ hm.directed_le]
    refine iSup_le fun n => h _ _ (by positivity) ?_
    exact (inv_le_one_of_one_le₀ (by simp)).trans (by simp)

theorem continuous_iff [DecidableEq V] (G : Graph V E) (L : Forms V) (p : E → ℝ) :
    TheoremTwo G L p ↔
    (Transverse G L → Holder p → ∃ d : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
      ∀ P : Set V, Selected G P →
      ∀ φ : Family V, Admissible P φ → Controlled φ d B →
      ∀ F : E → Plane → ℂ, Inputs p F volume →
      ∀ a b : ℝ, 0 < a → a ≤ b →
        continuousCost G L φ F (Ioc a b) ≤ ENNReal.ofReal C * normProduct p F volume) := by
  simp only [TheoremTwo, continuous_exhaustion]

end Entangled
