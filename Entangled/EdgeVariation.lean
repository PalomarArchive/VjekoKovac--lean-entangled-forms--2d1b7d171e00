module

public import Entangled.ConeVariation

/-!
# Variation after projection to the centre plane

For either endpoint weight we integrate the enlarged cell mass in the
unused centre coordinate first. This leaves exactly the cell length, even
for the outside cell, with extended nonnegative integrals throughout.
The common normalizer instead involves both centres simultaneously.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Cone
open scoped ENNReal

theorem enlargedMass_measurable (n m : ℕ) (i : Fin (m+2)) (t : ℝ) :
    Measurable (fun p => enlargedMass n m t p i) := by
  let s := symbol n m ⁻¹' {i}
  have hs : MeasurableSet s := symbol_measurable n m (measurableSet_singleton i)
  have he (p : ℝ) : enlargedMass n m t p i = ∫ x in s, Heat.enlarged t (x-p) :=
    integral_indicator hs
  simp_rw [he]
  have hm : Measurable (fun u : ℝ × ℝ => Heat.enlarged t (u.2-u.1)) :=
    Heat.enlarged_measurable.comp (measurable_const.prodMk (measurable_snd.sub measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem enlargedMass_projection (n m : ℕ) (i : Fin (m+2)) {t : ℝ} (ht : 0 < t) :
    (∫⁻ p, ENNReal.ofReal (enlargedMass n m t p i)) = volume (symbol n m ⁻¹' {i}) := by
  let s := symbol n m ⁻¹' {i}
  have hs : MeasurableSet s := symbol_measurable n m (measurableSet_singleton i)
  have he (p : ℝ) : ENNReal.ofReal (enlargedMass n m t p i) =
      ∫⁻ x in s, ENNReal.ofReal (Heat.enlarged t (x-p)) := by
    rw [enlargedMass, fibre, integral_indicator hs]
    exact ofReal_integral_eq_lintegral_ofReal
      ((Heat.enlarged_integrable ht).comp_sub_right p).integrableOn
        (ae_of_all _ fun x => (Heat.enlarged_pos ht _).le)
  simp_rw [he]
  have hm : Measurable (fun u : ℝ × ℝ => Heat.enlarged t (u.2-u.1)) :=
    Heat.enlarged_measurable.comp (measurable_const.prodMk (measurable_snd.sub measurable_fst))
  rw [lintegral_lintegral_swap hm.ennreal_ofReal.aemeasurable]
  simp_rw [lintegral_sub_left_eq_self (fun x => ENNReal.ofReal (Heat.enlarged t x)),
    ← ofReal_integral_eq_lintegral_ofReal (Heat.enlarged_integrable ht)
      (ae_of_all _ fun x => (Heat.enlarged_pos ht _).le), Heat.enlarged_mass ht]
  simp [s]

variable {m : ℕ} (n : ℕ) {τ : ℝ} {U : Fin (m+2) → Fin (m+2) → ℝ}

def endpointMotion (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (i : Fin (m+2)) (t : ℝ) (p : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (enlargedMass n m t p.1 i) *
    ENNReal.ofReal (gradientSize (endpointData n τ U i) t (fun _ => p.2))

theorem endpointMotion_measurable (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (i : Fin (m+2)) (t : ℝ) : Measurable (endpointMotion n τ U i t) := by
  exact ((enlargedMass_measurable n m i t).comp measurable_fst).ennreal_ofReal.mul
    (((measurable_gradientSize _).comp
      (measurable_const.prodMk (Measurable.of_eval fun _ => measurable_snd))).ennreal_ofReal)

theorem endpointMotion_projection (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (i : Fin (m+2)) {t : ℝ} (ht : 0 < t) :
    (∫⁻ p, endpointMotion n τ U i t p) =
      volume (symbol n m ⁻¹' {i}) *
      ∫⁻ q, ENNReal.ofReal (gradientSize (endpointData n τ U i) t q) := by
  let f (q : Fin 1 → ℝ) := ENNReal.ofReal (gradientSize (endpointData n τ U i) t q)
  have hm : Measurable f :=
    ((measurable_gradientSize _).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have he := (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have hh : Measurable (fun q : ℝ => f (fun _ => q)) := hm.comp he.measurable
  rw [Measure.volume_eq_prod, endpointMotion_def,
    lintegral_prod_mul (enlargedMass_measurable n m i t).ennreal_ofReal.aemeasurable
      hh.aemeasurable, enlargedMass_projection n m i ht]
  exact congrArg (_ * ·) (he.lintegral_comp hm)
  where
    endpointMotion_def : endpointMotion n τ U i t = fun p =>
        ENNReal.ofReal (enlargedMass n m t p.1 i) *
        ENNReal.ofReal (gradientSize (endpointData n τ U i) t (fun _ => p.2)) := rfl

theorem endpointMotion_window (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1)
    (i : Fin (m+2)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Ioc a b, ∫⁻ p, endpointMotion n τ U i t p) ≤
      volume (symbol n m ⁻¹' {i}) *
        (2 * ∫⁻ q, ENNReal.ofReal (endpoint n τ U i a q - τ/2)) := by
  let f (q : Fin 1 → ℝ) := ENNReal.ofReal (Cone.envelope (endpointData n τ U i) a q - τ/2)
  have he := (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have hq : (∫⁻ q, ENNReal.ofReal (endpoint n τ U i a q - τ/2)) = ∫⁻ q, f q :=
    (MeasurePreserving.lintegral_map_equiv f _ he).symm
  rw [hq]
  refine le_trans ?_ (mul_le_mul_right ((endpoint_control n hτ hU i).gradientSize_window ha hab) _)
  rw [← lintegral_const_mul _ (measurable_gradientSize _).ennreal_ofReal.lintegral_prod_right]
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact endpointMotion_projection n τ U i (ha.trans ht.1)


def normalMotion (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (t : ℝ) (p : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (gradientSize (normalData n τ U) t ![p.1, p.2])

theorem normalMotion_measurable (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (t : ℝ) : Measurable (normalMotion n τ U t) := by
  have he := (volume_preserving_finTwoArrow ℝ).symm _
  exact ((measurable_gradientSize _).comp (measurable_const.prodMk he.measurable)).ennreal_ofReal

private theorem integral_two (f : (Fin 2 → ℝ) → ℝ≥0∞) :
    (∫⁻ p, f p) = ∫⁻ p : Plane, f ![p.1, p.2] :=
  MeasurePreserving.lintegral_map_equiv f _ ((volume_preserving_finTwoArrow ℝ).symm _)

theorem normalMotion_window (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Ioc a b, ∫⁻ p, normalMotion n τ U t p) ≤
      2 * ∫⁻ p : Plane, ENNReal.ofReal (normal n τ U a p.1 p.2 - τ) := by
  have hh (t : ℝ) : (∫⁻ p, normalMotion n τ U t p) =
      ∫⁻ p, ENNReal.ofReal (gradientSize (normalData n τ U) t p) :=
    (integral_two (fun p => ENNReal.ofReal (gradientSize (normalData n τ U) t p))).symm
  simp_rw [hh]
  refine ((normal_control n hτ hU).gradientSize_window ha hab).trans_eq ?_
  let f (p : Fin 2 → ℝ) := ENNReal.ofReal (Cone.envelope (normalData n τ U) a p - τ)
  have heq : (∫⁻ p, f p) =
      ∫⁻ p : Plane, ENNReal.ofReal (normal n τ U a p.1 p.2 - τ) :=
    integral_two f
  exact congrArg ((2 : ℝ≥0∞) * ·) heq

/-- Sum all endpoint contributions before applying the common area bound. -/
theorem allEndpointMotion_window (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Ioc a b, ∫⁻ p, ∑ i, endpointMotion n τ U i t p) ≤
      2 * ∑ i, volume (symbol n m ⁻¹' {i}) *
        (∫⁻ q, ENNReal.ofReal (endpoint n τ U i a q - τ/2)) := by
  let f (i : Fin (m+2)) (t : ℝ) := volume (symbol n m ⁻¹' {i}) *
    ∫⁻ q, ENNReal.ofReal (gradientSize (endpointData n τ U i) t q)
  have hm (i : Fin (m+2)) : Measurable (f i) :=
    measurable_const.mul (measurable_gradientSize _).ennreal_ofReal.lintegral_prod_right
  have he (i : Fin (m+2)) :
      (∫⁻ t in Ioc a b, f i t) = ∫⁻ t in Ioc a b, ∫⁻ p, endpointMotion n τ U i t p := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (endpointMotion_projection n τ U i (ha.trans ht.1)).symm
  have hu : (∫⁻ t in Ioc a b, ∫⁻ p, ∑ i, endpointMotion n τ U i t p) =
      ∫⁻ t in Ioc a b, ∑ i, f i t := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [lintegral_finsetSum _ (fun i _ => endpointMotion_measurable n τ U i t)]
    exact Finset.sum_congr rfl fun i _ => endpointMotion_projection n τ U i (ha.trans ht.1)
  rw [hu, lintegral_finsetSum _ (fun i _ => hm i), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [he, mul_left_comm (2:ℝ≥0∞)]
  exact endpointMotion_window n hτ hU i ha hab

section Projection
variable {V E : Type} [Fintype E] (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e : E) (y : V → ℝ)

include hL

/-- The motion integral over the original centre plane is independent of
the applied shift. This holds pointwise in scale. -/
theorem affine_motion_eq (f : Plane → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (L (G.left e) z + y (G.left e), L (G.right e) z + y (G.right e))) =
      jac G L e * ∫⁻ p, f p := by
  let g (z : Plane) := edge G e (coord L 1 z y)
  have hg : Measurable g := (measurable_edge G e).comp ((measurable_center L).add_const _)
  have hm : volume.map g = jac G L e • volume := affine_edge_map G L hL 1 y e
  have he : (∫⁻ z, f (g z)) = jac G L e * ∫⁻ p, f p := by
    rw [← lintegral_map hf hg, hm, lintegral_smul_measure, smul_eq_mul]
  simpa [g, edge, coord, center] using he

/-- Transfer a plane budget back to the original centre variables, allowing
the shift to vary with scale. -/
theorem affine_motion_window (f : ℝ → Plane → ℝ≥0∞) (hf : ∀ t, Measurable (f t))
    {a b : ℝ} {M : ℝ≥0∞} (h : (∫⁻ t in Ioc a b, ∫⁻ p, f t p) ≤ M)
    (Y : ℝ → V → ℝ) :
    (∫⁻ t in Ioc a b, ∫⁻ z, f t
      (L (G.left e) z + Y t (G.left e), L (G.right e) z + Y t (G.right e))) ≤
      jac G L e * M := by
  simp_rw [fun t => affine_motion_eq G L hL e (Y t) (f t) (hf t)]
  rw [lintegral_const_mul' _ _ (show jac G L e ≠ ∞ from ENNReal.ofReal_ne_top)]
  exact mul_le_mul_right h _

end Projection
end Entangled.ContinuousGrid
