module

public import Entangled.ShiftAxis
public import Entangled.EdgeVariation
public import Entangled.ShiftProjection
public import Entangled.ShiftReweight

/-!
# Integrating the two nontangential estimates on a finite mesh

In §6.1 a row estimate costs one logarithm. Applying the same estimate
to the excess of the first row weights costs a second logarithm. We
work at each fixed positive scale and use Tonelli to integrate the
resulting bounds with respect to the other centre coordinate.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Real
open scoped ENNReal

variable {V E : Type} {m : ℕ}

private theorem table_slice_integrable (n : ℕ) {u : Fin (m+2) → ℝ} (hz : u 0 = 0) :
    Integrable (fun x => u (symbol n m x)) := by
  let s := Ico (-(n:ℝ)) n
  let f (x) := u (symbol n m x)
  have he : f = s.indicator f := by
    funext x
    by_cases h : x ∈ s
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact (congrArg u (show symbol n m x = 0 from ite_eq_right h)).trans hz
  have hs : volume s < ∞ := by
    unfold s
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => ‖u i‖)).bddAbove
  change Integrable f
  rw [he, integrable_indicator_iff measurableSet_Ico]
  exact IntegrableOn.of_bound hs
    ((measurable_of_finite u).comp (symbol_measurable n m)).aestronglyMeasurable C
    (ae_of_all _ fun x => hC ⟨symbol n m x,rfl⟩)

/-- The integral of the input modulus before taking either of the
one-dimensional maxima. -/
def tableMass (n : ℕ) (U : Fin (m+2) → Fin (m+2) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (U (symbol n m x) (symbol n m y))

private theorem table_measurable (n : ℕ) (U : Fin (m+2) → Fin (m+2) → ℝ) :
    Measurable (fun z : Plane => ENNReal.ofReal (U (symbol n m z.1) (symbol n m z.2))) :=
  ((measurable_of_finite (Function.uncurry U)).comp
    (((symbol_measurable n m).comp measurable_fst).prodMk
      ((symbol_measurable n m).comp measurable_snd))).ennreal_ofReal

theorem tableMass_swap (n : ℕ) (U : Fin (m+2) → Fin (m+2) → ℝ) :
    tableMass n (Function.swap U) = tableMass n U :=
  (lintegral_lintegral_swap (f := fun x y => ENNReal.ofReal
    (U (symbol n m x) (symbol n m y))) (table_measurable n U).aemeasurable).symm

theorem tableMass_le_areas (n : ℕ) (hn : 0 < n) (e : E)
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hS : ∀ i x, x ∉ S i → U i x = 0) :
    tableMass n (shiftEnvelope U e) ≤ ENNReal.ofReal (areas n m S e) := by
  let f (x) := ENNReal.ofReal ‖U e x‖
  let μ := (volume.restrict (box n)).map (project n m)
  have he (z : Plane) :
      ENNReal.ofReal (shiftEnvelope U e (symbol n m z.1) (symbol n m z.2)) =
        (box n).indicator (f ∘ project n m) z := by
    rw [shiftEnvelope, shiftInput, pad_symbol]
    by_cases hz : z ∈ box n <;> simp [f,hz]
  have hmass (x) : μ {x} = ENNReal.ofReal ((2*(n:ℝ)/((m:ℝ)+1))^2) := by
    have hh := project_mass n m hn x
    change μ.real {x} = _ at hh
    rw [← hh, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  calc
    _ = ∫⁻ z : Plane, ENNReal.ofReal (shiftEnvelope U e (symbol n m z.1) (symbol n m z.2)) := by
      rw [Measure.volume_eq_prod, lintegral_prod _ (table_measurable n _).aemeasurable]
      rfl
    _ = ∫⁻ x, f x ∂μ := by
      simp_rw [he]
      rw [lintegral_indicator (box_measurable n), lintegral_map (measurable_of_finite f)
        (project_measurable n m)]
      rfl
    _ ≤ ∑ x ∈ S e, μ {x} := by
      rw [lintegral_fintype,
        ← Finset.sum_subset (Finset.subset_univ (S e)) (fun x _ hx => by simp [f,hS e x hx])]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_of_le_one_left (bot_le) (ENNReal.ofReal_le_one.mpr (hU e x))
    _ = ENNReal.ofReal (areas n m S e) := by
      simp_rw [hmass]
      rw [Finset.sum_const, nsmul_eq_mul, areas, ENNReal.ofReal_mul (by positivity)]
      simp

/-- Explicit loss for one application of the clipped maximal inequality. -/
def axisCost (τ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (80 * log (2/τ))

private theorem lintegral_symbol (n m : ℕ) (g : Fin (m+2) → ℝ≥0∞) :
    (∫⁻ x, g (symbol n m x)) = ∑ i, volume (symbol n m ⁻¹' {i}) * g i := by
  rw [← lintegral_map (measurable_of_finite g) (symbol_measurable n m), lintegral_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply (symbol_measurable n m) (measurableSet_singleton i), mul_comm]

private theorem excess_to_lintegral {f g : ℝ → ℝ} {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hf : Integrable f) (hn : ∀ p, 0 ≤ f p) (hg : Integrable g) (hp : ∀ p, 0 ≤ g p)
    (h : (∫ p, f p) ≤ 80 * (∫ x, g x) * log (2/τ)) :
    (∫⁻ p, ENNReal.ofReal (f p)) ≤ axisCost τ * (∫⁻ x, ENNReal.ofReal (g x)) := by
  have hh : 0 ≤ log (2/τ) := log_nonneg ((one_le_div hτ.1).mpr (by linarith [hτ.2]))
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hn),
    ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hp),
    axisCost, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h.trans_eq (by ring))

section FixedScale

variable (n : ℕ) {τ t : ℝ} {U : Fin (m+2) → Fin (m+2) → ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1) (ht : 0 < t)
    (hz : ∀ i, U i 0 = 0) (hz' : ∀ i, U 0 i = 0)

include hτ hU ht

theorem endpoint_excess_nonneg (i : Fin (m+2)) (q : ℝ) :
    0 ≤ endpoint n τ U i t q - τ/2 :=
  sub_nonneg.mpr (endpoint_bounds n (Ioc_subset_Icc_self hτ) hU i ht q).1

include hz' in
theorem endpoint_excess_zero (q : ℝ) : endpoint n τ U 0 t q - τ/2 = 0 := by
  refine le_antisymm (sub_nonpos.mpr ?_) (endpoint_excess_nonneg n hτ hU ht _ _)
  refine csSup_le ⟨_, mem_image_of_mem _ (Cone.mem_region _ _)⟩ ?_
  rintro _ ⟨z,_,rfl⟩
  simp [endpointData, hz']
  exact (half_pos hτ.1).le

include hz in
/-- The factor on the left integrates over the original row coordinate.
Zero times infinite cell length is zero on the exterior label. -/
theorem lintegral_endpoints :
    (∑ i, volume (symbol n m ⁻¹' {i}) *
      (∫⁻ q, ENNReal.ofReal (endpoint n τ U i t q - τ/2))) ≤
      axisCost τ * tableMass n U := by
  rw [tableMass, lintegral_symbol n m (fun i => ∫⁻ y, ENNReal.ofReal (U i (symbol n m y))),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := table_slice_integrable n (hz i)
  obtain ⟨he,h⟩ := endpoint_excess n hτ hU ht i hi
  rw [mul_left_comm (axisCost τ)]
  exact mul_le_mul_right (excess_to_lintegral hτ he (endpoint_excess_nonneg n hτ hU ht i)
    hi (fun x => (hU i _).1) h) _

include hz hz' in
/-- Both one-dimensional estimates, in a fixed order of the two axes. -/
theorem lintegral_axis :
    (∫⁻ p : Plane, ENNReal.ofReal (axis n τ U t p.1 p.2 - τ)) ≤
      axisCost τ ^ 2 * tableMass n U := by
  let f (i : Fin (m+2)) (q : ℝ) := ENNReal.ofReal (endpoint n τ U i t q - τ/2)
  have he (q : ℝ) : (∫⁻ p, ENNReal.ofReal (axis n τ U t p q - τ)) ≤
      axisCost τ * ∫⁻ x, f (symbol n m x) q := by
    have hi := table_slice_integrable n
      (u := fun i => endpoint n τ U i t q - τ/2) (endpoint_excess_zero n hτ hU ht hz' q)
    obtain ⟨hi',h⟩ := axis_excess n hτ hU ht q hi
    exact excess_to_lintegral hτ hi' (fun p => sub_nonneg.mpr (axis_bounds n hτ hU ht p q).1)
      hi (fun x => endpoint_excess_nonneg n hτ hU ht (symbol n m x) q) h
  have hm (i : Fin (m+2)) : Measurable (f i) :=
    ((endpoint_measurable n hτ hU ht i).sub_const _).ennreal_ofReal
  have hax : Measurable (fun p : Plane => ENNReal.ofReal (axis n τ U t p.1 p.2 - τ)) :=
    ((axis_measurable n hτ hU ht).sub_const τ).ennreal_ofReal
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hax.aemeasurable]
  refine (lintegral_mono he).trans ?_
  rw [lintegral_const_mul' _ _ (show axisCost τ ≠ ∞ from ENNReal.ofReal_ne_top),
    sq, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans (le_of_eq ?_) (lintegral_endpoints n hτ hU ht hz)
  simp_rw [fun q => lintegral_symbol n m (fun i => f i q)]
  rw [lintegral_finsetSum _ (f := fun i q => volume (symbol n m ⁻¹' {i}) * f i q)
    (fun i _ => measurable_const.mul (hm i))]
  exact Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (hm i)

include hz hz' in
/-- The two orders in the normalizer together cost two applications
of the logarithmic estimate and a factor two. -/
theorem lintegral_normal :
    (∫⁻ p : Plane, ENNReal.ofReal (normal n τ U t p.1 p.2 - τ)) ≤
      2 * axisCost τ ^ 2 * tableMass n U := by
  have hU' : ∀ i j, Function.swap U i j ∈ Icc (0:ℝ) 1 := fun i j => hU j i
  have h₂ := lintegral_axis n hτ hU' ht hz' hz
  rw [tableMass_swap] at h₂
  have h₁ := lintegral_axis n hτ hU ht hz hz'
  have hm : Measurable (fun p : Plane => ENNReal.ofReal (axis n τ U t p.1 p.2 - τ)) :=
    ((axis_measurable n hτ hU ht).sub_const τ).ennreal_ofReal
  have he : (∫⁻ p : Plane, ENNReal.ofReal (axis n τ (Function.swap U) t p.2 p.1 - τ)) =
      ∫⁻ p : Plane, ENNReal.ofReal (axis n τ (Function.swap U) t p.1 p.2 - τ) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_swap (fun p => ENNReal.ofReal (axis n τ (Function.swap U) t p.1 p.2 - τ))
  refine le_trans (lintegral_mono fun p => (ENNReal.ofReal_le_ofReal
    (normal_sub_le_axes n hτ hU ht p.1 p.2)).trans ENNReal.ofReal_add_le) ?_
  rw [lintegral_add_left hm _, he]
  rw [mul_assoc, two_mul]
  exact add_le_add h₁ h₂

end FixedScale

/-- The enlarged-measure excess from one of the two ends of the edge. -/
def axisBudget (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (t : ℝ) (p : Plane) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (enlargedMass n m t p.1 i) *
    ENNReal.ofReal (endpoint n τ U i t p.2 - τ/2)

/-- The three nonnegative summands of the weight budget in §4.3. -/
def coneBudget (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (t : ℝ) (p : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (normal n τ U t p.1 p.2 - τ) +
    (axisBudget n τ U t p + axisBudget n τ (Function.swap U) t p.swap)

/-- All first variations, with the factor t from scale differentiation
cancelled by the scale measure dt/t. -/
def coneMotion (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (t : ℝ) (p : Plane) : ℝ≥0∞ :=
  normalMotion n τ U t p + ((∑ i, endpointMotion n τ U i t p) +
    ∑ i, endpointMotion n τ (Function.swap U) i t p.swap)

private theorem paired_integral (u v w : Plane → ℝ≥0∞)
    (hu : Measurable u) (hv : Measurable v) :
    (∫⁻ p, u p + (v p + w p.swap)) =
      (∫⁻ p, u p) + ((∫⁻ p, v p) + ∫⁻ p, w p) := by
  rw [lintegral_add_left hu, lintegral_add_left hv, Measure.volume_eq_prod,
    lintegral_prod_swap w]

private theorem axisCost_one {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) : 1 ≤ axisCost τ := by
  have ht := hτ.1
  have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 2/τ)
  rw [inv_div] at h
  exact ENNReal.one_le_ofReal.mpr (by linarith [hτ.2])

section Window
variable (n : ℕ) {τ t : ℝ} {U : Fin (m+2) → Fin (m+2) → ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1) (ht : 0 < t)
    (hz : ∀ i, U i 0 = 0) (hz' : ∀ i, U 0 i = 0)

include hτ hU ht

theorem axisBudget_measurable : Measurable (axisBudget n τ U t) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((enlargedMass_measurable n m i t).comp measurable_fst).ennreal_ofReal.mul
      (((endpoint_measurable n hτ hU ht i).comp measurable_snd).sub_const _).ennreal_ofReal

theorem coneBudget_measurable : Measurable (coneBudget n τ U t) := by
  have hU' : ∀ i j, Function.swap U i j ∈ Icc (0:ℝ) 1 := fun i j => hU j i
  exact ((normal_measurable n hτ hU ht).sub_const τ).ennreal_ofReal.add
    ((axisBudget_measurable n hτ hU ht).add
      ((axisBudget_measurable n hτ hU' ht).comp measurable_swap))

include hz in
theorem axisBudget_bound : (∫⁻ p, axisBudget n τ U t p) ≤ axisCost τ * tableMass n U := by
  let f (i : Fin (m+2)) (p : ℝ) := ENNReal.ofReal (enlargedMass n m t p i)
  let g (i : Fin (m+2)) (q : ℝ) := ENNReal.ofReal (endpoint n τ U i t q - τ/2)
  have hf (i) : Measurable (f i) := (enlargedMass_measurable n m i t).ennreal_ofReal
  have hg (i) : Measurable (g i) := ((endpoint_measurable n hτ hU ht i).sub_const _).ennreal_ofReal
  refine le_trans (le_of_eq ?_) (lintegral_endpoints n hτ hU ht hz)
  change (∫⁻ p : Plane, ∑ i, f i p.1 * g i p.2) = _
  rw [Measure.volume_eq_prod,
    lintegral_finsetSum _ (f := fun i (p : Plane) => f i p.1 * g i p.2)
      (fun i _ => ((hf i).comp measurable_fst).mul ((hg i).comp measurable_snd))]
  refine Finset.sum_congr rfl fun i _ =>
    (lintegral_prod_mul (hf i).aemeasurable (hg i).aemeasurable).trans ?_
  exact congrArg (· * ∫⁻ q, g i q) (enlargedMass_projection n m i ht)

include hz hz' in
theorem coneBudget_bound : (∫⁻ p, coneBudget n τ U t p) ≤
    4 * axisCost τ ^ 2 * tableMass n U := by
  have hU' : ∀ i j, Function.swap U i j ∈ Icc (0:ℝ) 1 := fun i j => hU j i
  have hm : Measurable (fun p : Plane => ENNReal.ofReal (normal n τ U t p.1 p.2 - τ)) :=
    ((normal_measurable n hτ hU ht).sub_const τ).ennreal_ofReal
  have hx := axisBudget_bound n hτ hU ht hz
  have hy := axisBudget_bound n hτ hU' ht hz'
  rw [tableMass_swap] at hy
  have hh : axisCost τ * tableMass n U ≤ axisCost τ ^ 2 * tableMass n U :=
    mul_le_mul_left (by rw [sq]; exact le_mul_of_one_le_right' (axisCost_one hτ)) _
  refine (paired_integral _ _ (axisBudget n τ (Function.swap U) t) hm
    (axisBudget_measurable n hτ hU ht)).trans_le ?_
  refine (add_le_add (lintegral_normal n hτ hU ht hz hz')
    (add_le_add (hx.trans hh) (hy.trans hh))).trans_eq ?_
  ring

omit hτ hU ht in
theorem coneMotion_measurable (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ) (t : ℝ) :
    Measurable (coneMotion n τ U t) :=
  (normalMotion_measurable n τ U t).add
    ((Finset.measurable_fun_sum _ fun i _ => endpointMotion_measurable n τ U i t).add
      ((Finset.measurable_fun_sum _ fun i _ => endpointMotion_measurable n τ (Function.swap U) i t).comp
        measurable_swap))

end Window

private theorem enlargedMass_joint (n m : ℕ) (i : Fin (m+2)) :
    Measurable (fun z : ℝ × ℝ => enlargedMass n m z.1 z.2 i) := by
  let s := symbol n m ⁻¹' {i}
  have hs : MeasurableSet s := symbol_measurable n m (measurableSet_singleton i)
  have he (t p : ℝ) : enlargedMass n m t p i = ∫ x in s, Heat.enlarged t (x-p) :=
    integral_indicator hs
  simp_rw [he]
  have hm : Measurable (fun u : (ℝ × ℝ) × ℝ => Heat.enlarged u.1.1 (u.2-u.1.2)) :=
    Heat.enlarged_measurable.comp (measurable_fst.fst.prodMk (measurable_snd.sub measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem endpointMotion_joint (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (i : Fin (m+2)) : Measurable (Function.uncurry (endpointMotion n τ U i)) :=
  ((enlargedMass_joint n m i).comp (measurable_fst.prodMk measurable_snd.fst)).ennreal_ofReal.mul
    (((Cone.measurable_gradientSize _).comp
      (measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd.snd))).ennreal_ofReal)

private theorem normalMotion_joint (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ) :
    Measurable (Function.uncurry (normalMotion n τ U)) := by
  have he := (volume_preserving_finTwoArrow ℝ).symm _
  exact ((Cone.measurable_gradientSize _).comp
    (measurable_fst.prodMk (he.measurable.comp measurable_snd))).ennreal_ofReal

/-- Integrating the three gradient terms of §6.1 costs at most twice
the upper bound on the corresponding excesses at the first scale. -/
theorem coneMotion_bound (n : ℕ) {τ a b : ℝ} {U : Fin (m+2) → Fin (m+2) → ℝ}
    (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1)
    (hz : ∀ i, U i 0 = 0) (hz' : ∀ i, U 0 i = 0) (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Ioc a b, ∫⁻ p, coneMotion n τ U t p) ≤
      8 * axisCost τ ^ 2 * tableMass n U := by
  have hU' : ∀ i j, Function.swap U i j ∈ Icc (0:ℝ) 1 := fun i j => hU j i
  have hτ' := Ioc_subset_Icc_self hτ
  let F (W : Fin (m+2) → Fin (m+2) → ℝ) (t : ℝ) (p : Plane) :=
    ∑ i, endpointMotion n τ W i t p
  have hF : Measurable (Function.uncurry (F U)) :=
    Finset.measurable_fun_sum _ fun i _ => endpointMotion_joint n τ U i
  have he (t : ℝ) : (∫⁻ p, coneMotion n τ U t p) =
      (∫⁻ p, normalMotion n τ U t p) + ((∫⁻ p, F U t p) +
        ∫⁻ p, F (Function.swap U) t p) :=
    paired_integral _ (F U t) (F (Function.swap U) t)
      (normalMotion_measurable n τ U t)
      (Finset.measurable_fun_sum _ fun i _ => endpointMotion_measurable n τ U i t)
  have hx := (allEndpointMotion_window n hτ' hU ha hab).trans
    (mul_le_mul_right (lintegral_endpoints n hτ hU ha hz) 2)
  have hy := (allEndpointMotion_window n hτ' hU' ha hab).trans
    (mul_le_mul_right (lintegral_endpoints n hτ hU' ha hz') 2)
  rw [tableMass_swap] at hy
  have hh : 2 * (axisCost τ * tableMass n U) ≤ 2 * (axisCost τ ^ 2 * tableMass n U) :=
    mul_le_mul_right (mul_le_mul_left (by rw [sq]; exact le_mul_of_one_le_right' (axisCost_one hτ)) _) _
  have hn := (normalMotion_window n hτ' hU ha hab).trans
    (mul_le_mul_right (lintegral_normal n hτ hU ha hz hz') 2)
  simp_rw [he]
  rw [lintegral_add_left (normalMotion_joint n τ U).lintegral_prod_right _,
    lintegral_add_left hF.lintegral_prod_right _]
  refine (add_le_add hn (add_le_add (hx.trans hh) (hy.trans hh))).trans_eq ?_
  ring

section ActualTable

variable [Fintype E] (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e : E) (n : ℕ) (hn : 0 < n) (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hS : ∀ i x, x ∉ S i → U i x = 0) {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1)

include hL hn hU hS hτ

/-- The uniform fixed-scale bound of §4.3 on the actual centre plane.
One can choose e to have minimum support area. -/
theorem shiftBudget_bound {t : ℝ} (ht : 0 < t) (y : V → ℝ) :
    (∫⁻ z, coneBudget n τ (shiftEnvelope U e) t
      (L (G.left e) z + y (G.left e), L (G.right e) z + y (G.right e))) ≤
      jac G L e * (4 * axisCost τ ^ 2 * ENNReal.ofReal (areas n m S e)) := by
  have hu := shiftEnvelope_bounds hU e
  have hz : ∀ i, shiftEnvelope U e i 0 = 0 := by
    intro i
    cases i using Fin.cases <;> simp [shiftEnvelope,shiftInput,pad]
  have hz' : ∀ i, shiftEnvelope U e 0 i = 0 := by simp [shiftEnvelope,shiftInput,pad]
  rw [affine_motion_eq G L hL e y _ (coneBudget_measurable n hτ hu ht)]
  exact mul_le_mul_right ((coneBudget_bound n hτ hu ht hz hz').trans
    (mul_le_mul_right (tableMass_le_areas n hn e S U hU hS) _)) _

/-- The integrated variation estimate on every scale interval, allowing
arbitrary movement of the shift. The centre integral does not depend on it. -/
theorem shiftMotion_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (Y : ℝ → V → ℝ) :
    (∫⁻ t in Ioc a b, ∫⁻ z, coneMotion n τ (shiftEnvelope U e) t
      (L (G.left e) z + Y t (G.left e), L (G.right e) z + Y t (G.right e))) ≤
      jac G L e * (8 * axisCost τ ^ 2 * ENNReal.ofReal (areas n m S e)) := by
  have hu := shiftEnvelope_bounds hU e
  have hz : ∀ i, shiftEnvelope U e i 0 = 0 := by
    intro i
    cases i using Fin.cases <;> simp [shiftEnvelope,shiftInput,pad]
  have hz' : ∀ i, shiftEnvelope U e 0 i = 0 := by simp [shiftEnvelope,shiftInput,pad]
  exact affine_motion_window G L hL e _ (coneMotion_measurable n τ (shiftEnvelope U e))
    ((coneMotion_bound n hτ hu hz hz' ha hab).trans
      (mul_le_mul_right (tableMass_le_areas n hn e S U hU hS) _)) Y

/-- The full integrated variation bound. The shift can be supremized
at every scale, before integrating over the whole positive half-line. -/
theorem shiftMotion_global :
    (∫⁻ t in Ioi (0:ℝ), ⨆ y : V → ℝ, ∫⁻ z, coneMotion n τ (shiftEnvelope U e) t
      (L (G.left e) z + y (G.left e), L (G.right e) z + y (G.right e))) ≤
      jac G L e * (8 * axisCost τ ^ 2 * ENNReal.ofReal (areas n m S e)) := by
  let f := coneMotion n τ (shiftEnvelope U e)
  let F (t : ℝ) (y : V → ℝ) := ∫⁻ z, f t
    (L (G.left e) z + y (G.left e), L (G.right e) z + y (G.right e))
  have he (t : ℝ) : (⨆ y : V → ℝ, F t y) = F t 0 := by
    refine le_antisymm (iSup_le fun y => ?_) (le_iSup _ _)
    have hm := coneMotion_measurable n τ (shiftEnvelope U e) t
    exact (affine_motion_eq G L hL e y (f t) hm).trans_le
      (affine_motion_eq G L hL e 0 (f t) hm).ge
  change (∫⁻ t in Ioi (0:ℝ), ⨆ y : V → ℝ, F t y) ≤ _
  simp_rw [he]
  let s (j : ℕ) := Ioc ((j:ℝ)+1)⁻¹ ((j:ℝ)+1)
  have hm : Monotone s := fun i j hij =>
    Ioc_subset_Ioc (inv_anti₀ (by positivity) (by gcongr)) (by gcongr)
  have hs : Ioi (0:ℝ) = ⋃ j, s j := by
    ext x
    simp only [s, mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := exists_nat_gt (max x⁻¹ x)
      rw [max_lt_iff] at hj
      exact ⟨j, (inv_lt_comm₀ (by positivity) hx).mpr (by linarith), by linarith⟩
    · rintro ⟨j,hj,_⟩
      exact lt_trans (by positivity) hj
  rw [hs, setLIntegral_iUnion_of_directed _ hm.directed_le]
  refine iSup_le fun j => shiftMotion_bound G L hL e n hn S U hU hS hτ
    (a := ((j:ℝ)+1)⁻¹) (b := (j:ℝ)+1) (by positivity) ?_ (fun _ => 0)
  exact (inv_le_one_of_one_le₀ (by simp)).trans (by simp)

end ActualTable

end Entangled.ContinuousGrid

