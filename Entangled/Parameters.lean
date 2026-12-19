module

public import Entangled.Continuous

@[expose] public section

/-!
# Measurability in the center and scale

The input representatives need only belong to the indicated Lᵖ spaces.
We replace their graph product once by a Borel representative, with a
single exceptional set in vertex space independent of all parameters.
Then the measurability assumptions on the Schwartz family suffice.
-/

noncomputable section
namespace Entangled
open MeasureTheory Set
open scoped ENNReal

theorem measurable_absIntegral {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (f : A → X → ℂ) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun u => absIntegral μ (f u)) := by
  classical
  unfold absIntegral
  exact Measurable.ite (measurableSet_integrable hf.stronglyMeasurable)
    hf.stronglyMeasurable.integral_prod_right.measurable.enorm measurable_const

variable {V E : Type} [Fintype V] [Fintype E]

/-- At scale one, almost every center gives an a.e. measurable translate
of the graph product. Undoing just one translation suffices. -/
theorem graphProduct_aesm (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    {p : E → ℝ} (F : E → Plane → ℂ) (hF : Inputs p F volume) :
    AEStronglyMeasurable (graphProduct G F) volume := by
  obtain ⟨z, hz⟩ := (joint_aesm G L ht F hF 1).prodMk_left.exists
  have h : MeasurePreserving (fun x => -center L z + x) volume volume :=
    ⟨measurable_const.add measurable_id, map_add_left_eq_self volume _⟩
  simpa only [Function.comp_def, coord, one_smul, add_neg_cancel_left] using
    hz.comp_quasiMeasurePreserving h.quasiMeasurePreserving

/-- Borel measurability of the guarded absolute integral at positive scales. -/
theorem measurable_local_cost (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    {p : E → ℝ} (F : E → Plane → ℂ) (hF : Inputs p F volume)
    {P : Set V} {φ : Family V} [DecidableEq V] (ha : Admissible P φ) :
    Measurable (fun u : Ioi (0 : ℝ) × Plane =>
      absIntegral volume (localForm G L φ F u.2 u.1.val)) := by
  let h := graphProduct_aesm G L ht F hF
  let g := h.mk (graphProduct G F)
  let f (u : Ioi (0 : ℝ) × Plane) (x : V → ℝ) :=
    ((u.1.val ^ Fintype.card V)⁻¹ : ℝ) • (g x * φ u.2 u.1.val (u.1.val⁻¹ • (x - center L u.2)))
  have he (u : Ioi (0 : ℝ) × Plane) : localForm G L φ F u.2 u.1.val =ᵐ[volume] f u := by
    filter_upwards [h.ae_eq_mk] with x hx
    simp only [localForm, f, g, hx]
  have hi (u : Ioi (0 : ℝ) × Plane) :
      absIntegral volume (localForm G L φ F u.2 u.1.val) = absIntegral volume (f u) := by
    unfold absIntegral
    rw [integrable_congr (he u), integral_congr_ae (he u)]
  simp_rw [hi]
  apply measurable_absIntegral
  have hT : Measurable (fun v : (Ioi (0 : ℝ) × Plane) × (V → ℝ) => v.1.1.val) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hz : Measurable (fun v : (Ioi (0 : ℝ) × Plane) × (V → ℝ) => v.1.2) :=
    measurable_snd.comp measurable_fst
  have hφ := ha.joint.comp (hz.prodMk ((measurable_fst.comp measurable_fst).prodMk
    (hT.inv.smul (measurable_snd.sub ((measurable_center L).comp hz)))))
  exact (hT.pow_const (Fintype.card V)).inv.smul
    ((h.stronglyMeasurable_mk.measurable.comp measurable_snd).mul hφ)

/-- In particular the scale integral is a Lebesgue integral of a measurable
nonnegative function, even before establishing a scale-uniform bound. -/
theorem measurable_scale_cost (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    {p : E → ℝ} (F : E → Plane → ℂ) (hF : Inputs p F volume)
    {P : Set V} {φ : Family V} [DecidableEq V] (ha : Admissible P φ) :
    Measurable (fun T : Ioi (0 : ℝ) => scaleCost G L φ F T.val) :=
  (measurable_local_cost G L ht F hF ha).lintegral_prod_right'

theorem measurable_scale_integrand (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    {p : E → ℝ} (F : E → Plane → ℂ) (hF : Inputs p F volume)
    {P : Set V} {φ : Family V} [DecidableEq V] (ha : Admissible P φ) :
    AEMeasurable (fun T => scaleCost G L φ F T * ENNReal.ofReal T⁻¹)
      (volume.restrict (Ioi 0)) := by
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi
  exact (measurable_scale_cost G L ht F hF ha).mul measurable_subtype_coe.inv.ennreal_ofReal

/-- A fixed translation of the radial envelope costs only a polynomial
factor. We use this to upgrade integrability at almost every center to
integrability at every center. -/
theorem envelope_translate (a v : V → ℝ) :
    envelope (a + v) ≤ ENNReal.ofReal ((1 + ‖a‖) ^ (Fintype.card V + 1)) * envelope v := by
  let k := Fintype.card V + 1
  have h : 1 + ‖v‖ ≤ (1 + ‖a‖) * (1 + ‖a + v‖) := by
    have hu := norm_sub_le (a + v) a
    rw [add_sub_cancel_left] at hu
    linarith [mul_nonneg (norm_nonneg a) (norm_nonneg (a + v))]
  rw [envelope, envelope, mul_left_comm]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_comm]
  exact (pow_le_pow_left₀ (by positivity) h k).trans_eq (mul_pow _ _ _)

/-- The absolute envelope integral is finite at a center. This computation
uses no cancellation and applies at each fixed real scale. -/
private theorem some_center (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (p : E → ℝ) (hp : Holder p) (F : E → Plane → ℂ) (hF : Inputs p F volume) (T : ℝ) :
    ∃ z : Plane, (∫⁻ v, ‖graphProduct G F (coord L T z v)‖ₑ * envelope v) < ∞ := by
  let g (z : Plane) (v : V → ℝ) := ‖graphProduct G F (coord L T z v)‖ₑ * envelope v
  have hm : AEMeasurable (Function.uncurry g) (volume.prod volume) :=
    (joint_aesm G L ht F hF T).enorm.mul ((measurable_envelope V).comp measurable_snd).aemeasurable
  let A := (∏ e, jac G L e ^ (1 / p e)) * normProduct p F volume
  have hA : A < ∞ := by
    refine ENNReal.mul_lt_top (ENNReal.prod_lt_top fun e _ => ?_) (normProduct_lt_top hF)
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr (zero_lt_one.trans (hp.interior e)).le)
      ENNReal.ofReal_ne_top
  have hfin : (∫⁻ z, ∫⁻ v, g z v) < ∞ := by
    rw [lintegral_lintegral_swap hm]
    refine lt_of_le_of_lt (b := ∫⁻ v : V → ℝ, A * envelope v) (lintegral_mono ?_) ?_
    · intro v
      dsimp only [g]
      rw [lintegral_mul_const' (envelope v) _ (by unfold envelope; finiteness)]
      exact mul_le_mul_left (shifted_holder G L ht p hp F hF T v) _
    · rw [lintegral_const_mul _ (measurable_envelope V)]
      exact ENNReal.mul_lt_top hA (envelope_finite V)
  exact (ae_lt_top' hm.lintegral_prod_right' hfin.ne).exists

theorem finite_at_every_center (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (p : E → ℝ) (hp : Holder p) (F : E → Plane → ℂ) (hF : Inputs p F volume)
    (z : Plane) {T : ℝ} (hT : 0 < T) :
    (∫⁻ v, ‖graphProduct G F (coord L T z v)‖ₑ * envelope v) < ∞ := by
  obtain ⟨y, hy⟩ := some_center G L ht p hp F hF T
  let a := T⁻¹ • (center L y - center L z)
  let c := ENNReal.ofReal ((1 + ‖a‖) ^ (Fintype.card V + 1))
  have he (v : V → ℝ) : coord L T z (a + v) = coord L T y v := by
    unfold coord a
    rw [smul_add, smul_inv_smul₀ hT.ne', ← add_assoc, add_sub_cancel]
  rw [← lintegral_add_left_eq_self _ a]
  refine lt_of_le_of_lt (b := ∫⁻ v,
    c * (‖graphProduct G F (coord L T y v)‖ₑ * envelope v)) (lintegral_mono ?_) ?_
  · intro v
    dsimp only
    rw [he, mul_left_comm c]
    exact mul_le_mul_right (envelope_translate a v) _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hy

/-- Integrability for the translated and rescaled integral at every positive
scale. The kernel may vary freely in the parameters. -/
theorem shifted_integrable (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (p : E → ℝ) (hp : Holder p) (F : E → Plane → ℂ) (hF : Inputs p F volume)
    (φ : Family V) (z : Plane) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v => graphProduct G F (coord L T z v) * φ z T v) volume := by
  let B := max (SchwartzMap.seminorm ℝ 0 0 (φ z T))
    (SchwartzMap.seminorm ℝ (Fintype.card V + 1) 0 (φ z T))
  have h : MeasurePreserving (fun x => center L z + x) volume volume :=
    ⟨measurable_const.add measurable_id, map_add_left_eq_self volume _⟩
  have hcoord : QuasiMeasurePreserving (coord L T z) volume volume :=
    h.quasiMeasurePreserving.comp (Measure.quasiMeasurePreserving_smul volume hT.ne')
  refine ⟨((graphProduct_aesm G L ht F hF).comp_quasiMeasurePreserving hcoord).mul
    (φ z T).continuous.measurable.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (b := ∫⁻ v, ENNReal.ofReal B *
    (‖graphProduct G F (coord L T z v)‖ₑ * envelope v)) (lintegral_mono ?_) ?_
  · intro v
    dsimp only
    rw [enorm_mul, mul_left_comm (ENNReal.ofReal B)]
    exact mul_le_mul_right (envelope_bound (φ z T) B (le_max_left _ _) (le_max_right _ _) v) _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (finite_at_every_center G L ht p hp F hF z hT)

/-- The inner integral in the continuous graph bound exists at every center and positive scale.
No exceptional set of parameters or support condition on the inputs is needed. -/
theorem localForm_integrable (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (p : E → ℝ) (hp : Holder p) (F : E → Plane → ℂ) (hF : Inputs p F volume)
    (φ : Family V) (z : Plane) {T : ℝ} (hT : 0 < T) :
    Integrable (localForm G L φ F z T) volume := by
  have he := local_change G L φ F z hT
  by_contra hn
  unfold absIntegral at he
  rw [ite_eq_right hn, ite_eq_left (shifted_integrable G L ht p hp F hF φ z hT)] at he
  exact enorm_ne_top he.symm

end Entangled
