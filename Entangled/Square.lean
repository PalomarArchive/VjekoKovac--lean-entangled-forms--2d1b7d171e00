module

public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuous square functions at a single edge

This file treats a fixed mean-zero Schwartz kernel on the edge plane. The
argument uses mathlib's Schwartz convolution and Plancherel theorems. It is
an independent argument for this special case. It does not treat general
kernels varying with center and scale.
-/

noncomputable section
namespace Entangled.Square

open MeasureTheory Set Real Module
open scoped FourierTransform SchwartzMap ENNReal InnerProductSpace

section Radial

/-- Integrating the two power bounds at the point where `t * r = 1`. -/
theorem radial_bound {A B r : ℝ} (hr : 0 < r) (u : ℝ → ℝ)
    (hu : ∀ t, 0 ≤ u t) (hlo : ∀ t, 0 < t → u t ≤ A * (t * r))
    (hhi : ∀ t, 0 < t → t * r * u t ≤ B) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (u t ^ 2) * ENNReal.ofReal t⁻¹) ≤
      ENNReal.ofReal (A ^ 2 / 2 + B ^ 2 / 2) := by
  have hr' : 0 < r⁻¹ := by positivity
  rw [← Ioc_union_Ioi_eq_Ioi hr'.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add
  · have hi : IntegrableOn (fun t : ℝ => (A * r) ^ 2 * t) (Ioc 0 r⁻¹) :=
      (continuous_const.mul continuous_id).integrableOn_Ioc
    have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 r⁻¹)] (fun t : ℝ => (A * r) ^ 2 * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (sq_nonneg _) ht.1.le
    have hv : (∫ t in Ioc 0 r⁻¹, (A * r) ^ 2 * t) = A ^ 2 / 2 := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hr'.le, integral_id]
      field_simp
      ring
    rw [← hv, ofReal_integral_eq_lintegral_ofReal hi hn]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := ht.1
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hu t) (hlo t ht') 2) (inv_nonneg.mpr ht'.le)) ?_
    apply le_of_eq
    field_simp
  · have he : (-3 : ℝ) < -1 := by norm_num
    have hi := (integrableOn_Ioi_rpow_of_lt he hr').const_mul ((B / r) ^ 2)
    have hn : 0 ≤ᵐ[volume.restrict (Ioi r⁻¹)] (fun t : ℝ => (B / r) ^ 2 * t ^ (-3 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := hr'.trans ht
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht'.le _)
    have hv : (∫ t in Ioi r⁻¹, (B / r) ^ 2 * t ^ (-3 : ℝ)) = B ^ 2 / 2 := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt he hr',
        show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg hr'.le, Real.rpow_two]
      field_simp
    rw [← hv, ofReal_integral_eq_lintegral_ofReal hi hn]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := hr'.trans ht
    have hh : u t ≤ B / (t * r) :=
      (le_div_iff₀' (by positivity)).mpr (hhi t ht')
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hu t) hh 2) (inv_nonneg.mpr ht'.le)) ?_
    apply le_of_eq
    rw [Real.rpow_neg ht'.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp

end Radial

section Plancherel

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- The constant is a seminorm bound for the Fourier transform. -/
def cost (ψ : 𝓢(X, ℂ)) : ℝ :=
  (SchwartzMap.seminorm ℝ 0 1 (𝓕 ψ)) ^ 2 / 2 +
  (SchwartzMap.seminorm ℝ 1 0 (𝓕 ψ)) ^ 2 / 2

theorem cost_nonneg (ψ : 𝓢(X, ℂ)) : 0 ≤ cost ψ := by unfold cost; positivity

theorem ray_estimate (ψ : 𝓢(X, ℂ)) (hψ : (∫ x, ψ x) = 0) (ξ : X) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖(𝓕 ψ) ((-t) • ξ)‖ ^ 2) * ENNReal.ofReal t⁻¹) ≤
      ENNReal.ofReal (cost ψ) := by
  have hz : (𝓕 ψ) 0 = 0 := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simpa using hψ
  by_cases hξ : ξ = 0
  · simp [hξ, hz]
  have hnorm (t : ℝ) (ht : 0 < t) : ‖(-t) • ξ‖ = t * ‖ξ‖ := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos ht]
  unfold cost
  refine radial_bound (norm_pos_iff.mpr hξ) (fun t => ‖(𝓕 ψ) ((-t) • ξ)‖)
    (fun t => norm_nonneg ((𝓕 ψ) ((-t) • ξ))) ?_ ?_
  · intro t ht
    have hder (x : X) (_ : x ∈ (univ : Set X)) :
        ‖fderiv ℝ ⇑(𝓕 ψ : 𝓢(X, ℂ)) x‖ ≤ SchwartzMap.seminorm ℝ 0 1 (𝓕 ψ) := by
      rw [← norm_iteratedFDeriv_one]
      exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ _ _
    have hl := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (𝓕 ψ).differentiable x) hder (convex_univ)
      (mem_univ (0 : X)) (mem_univ ((-t) • ξ))
    rwa [hz, sub_zero, sub_zero, hnorm t ht] at hl
  · intro t ht
    have hh := SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 ψ) 1 ((-t) • ξ)
    rwa [pow_one, hnorm t ht] at hh

/-- The linear change of variables `x ↦ (-t)⁻¹ • x`. -/
def inverseDil (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] {t : ℝ}
    (ht : 0 < t) : X ≃L[ℝ] X where
  toFun x := (-t)⁻¹ • x
  invFun x := -t • x
  left_inv := fun _ => smul_inv_smul₀ (neg_ne_zero.mpr ht.ne') _
  right_inv := fun _ => inv_smul_smul₀ (neg_ne_zero.mpr ht.ne') _
  map_add' := fun _ _ => smul_add _ _ _
  map_smul' := fun _ _ => smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def dilated (ψ : 𝓢(X, ℂ)) {t : ℝ} (ht : 0 < t) : 𝓢(X, ℂ) :=
  |((-t) ^ finrank ℝ X)⁻¹| •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (inverseDil X ht) ψ

theorem dilated_integral (ψ : 𝓢(X, ℂ)) {t : ℝ} (ht : 0 < t) (f : X → ℂ) :
    (∫ x, dilated ψ ht x * f x) = ∫ v, ψ v * f ((-t) • v) := by
  have hc := Measure.integral_comp_smul volume
    (fun x : X => ψ ((-t)⁻¹ • x) * f x) (-t)
  simp only [inv_smul_smul₀ (neg_ne_zero.mpr ht.ne')] at hc
  rw [hc, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  change (|((-t) ^ finrank ℝ X)⁻¹| • ψ ((-t)⁻¹ • x)) * f x = _
  rw [smul_mul_assoc]

theorem dilated_fourier (ψ : 𝓢(X, ℂ)) {t : ℝ} (ht : 0 < t) (ξ : X) :
    (𝓕 (dilated ψ ht)) ξ = (𝓕 ψ) ((-t) • ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  simp only [Circle.smul_def, smul_eq_mul, real_inner_smul_right]
  simp_rw [mul_comm _ (dilated ψ ht _), mul_comm _ (ψ _)]
  rw [dilated_integral ψ ht (fun x => (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ))]
  simp only [real_inner_smul_left]

def transform (g ψ : 𝓢(X, ℂ)) {t : ℝ} (ht : 0 < t) : 𝓢(X, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (dilated ψ ht) g

theorem transform_apply (g ψ : 𝓢(X, ℂ)) {t : ℝ} (ht : 0 < t) (z : X) :
    transform g ψ ht z = ∫ v, g (z + t • v) * ψ v := by
  rw [transform, SchwartzMap.convolution_apply, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [dilated_integral ψ ht (fun x => g (z - x))]
  simp only [neg_smul, sub_neg_eq_add, mul_comm]

theorem transform_fourier (g ψ : 𝓢(X, ℂ)) {t : ℝ} (ht : 0 < t) (ξ : X) :
    (𝓕 (transform g ψ ht)) ξ = (𝓕 ψ) ((-t) • ξ) * (𝓕 g) ξ := by
  rw [transform, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
    ContinuousLinearMap.mul_apply', dilated_fourier]

theorem plancherel (f : 𝓢(X, ℂ)) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) = ∫⁻ ξ, ENNReal.ofReal (‖(𝓕 f) ξ‖ ^ 2) := by
  have hi (g : 𝓢(X, ℂ)) : Integrable (fun x => ‖g x‖ ^ 2) :=
    (g.memLp ((2 : ℕ) : ℝ≥0∞)).integrable_norm_pow (by decide)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi f) (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (hi (𝓕 f)) (ae_of_all _ fun _ => sq_nonneg _),
    SchwartzMap.integral_norm_sq_fourier]

theorem single_scale (g ψ : 𝓢(X, ℂ)) {t : ℝ} (ht : 0 < t) :
    (∫⁻ z : X, ENNReal.ofReal (‖∫ v, g (z + t • v) * ψ v‖ ^ 2)) =
      ∫⁻ ξ : X, ENNReal.ofReal (‖(𝓕 ψ) ((-t) • ξ)‖ ^ 2) * ENNReal.ofReal (‖(𝓕 g) ξ‖ ^ 2) := by
  simp_rw [← transform_apply g ψ ht, plancherel (transform g ψ ht), transform_fourier,
    norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

/-- The uniform square-function inequality in every finite real Hilbert space.
The two outer integrals use nonnegative extended values. -/
theorem square_function (g ψ : 𝓢(X, ℂ)) (hψ : (∫ x, ψ x) = 0) :
    (∫⁻ t in Ioi (0 : ℝ), (∫⁻ z : X, ENNReal.ofReal (‖∫ v, g (z + t • v) * ψ v‖ ^ 2)) *
      ENNReal.ofReal t⁻¹) ≤ ENNReal.ofReal (cost ψ) * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2) := by
  let a := fun (t : ℝ) (ξ : X) => ENNReal.ofReal (‖(𝓕 ψ) ((-t) • ξ)‖ ^ 2) * ENNReal.ofReal t⁻¹
  let b := fun ξ : X => ENNReal.ofReal (‖(𝓕 g) ξ‖ ^ 2)
  have hc : Continuous (⇑(𝓕 ψ : 𝓢(X, ℂ))) := (𝓕 ψ).continuous
  have hd : Continuous (⇑(𝓕 g : 𝓢(X, ℂ))) := (𝓕 g).continuous
  have hb : Measurable b := by unfold b; fun_prop
  have hm : Measurable (Function.uncurry (fun t ξ => a t ξ * b ξ)) := by
    unfold Function.uncurry a
    fun_prop
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ξ, a t ξ * b ξ := by
      refine setLIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      dsimp only
      rw [single_scale g ψ ht, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr_ae (ae_of_all _ fun ξ => mul_right_comm _ _ _)
    _ = ∫⁻ ξ, ∫⁻ t in Ioi (0 : ℝ), a t ξ * b ξ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (cost ψ) * b ξ := by
      refine lintegral_mono fun ξ => ?_
      rw [lintegral_mul_const' _ _ (by unfold b; exact ENNReal.ofReal_ne_top)]
      exact mul_le_mul_left (ray_estimate ψ hψ ξ) (b ξ)
    _ = _ := by rw [lintegral_const_mul _ hb, plancherel g]

end Plancherel

section Plane

/-- Transport to Euclidean norm without changing the product Lebesgue measure. -/
def euclidean (f : 𝓢(ℝ × ℝ, ℂ)) : 𝓢(WithLp 2 (ℝ × ℝ), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) f

theorem square_plane (g ψ : 𝓢(ℝ × ℝ, ℂ)) (hψ : (∫ x, ψ x) = 0) :
    (∫⁻ t in Ioi (0 : ℝ), (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (‖∫ v, g (z + t • v) * ψ v‖ ^ 2)) *
      ENNReal.ofReal t⁻¹) ≤
      ENNReal.ofReal (cost (euclidean ψ)) * ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2) := by
  have hp := WithLp.volume_preserving_ofLp ℝ ℝ
  have he : MeasurableEmbedding (@WithLp.ofLp 2 (ℝ × ℝ)) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding
  have hψ' : (∫ x, euclidean ψ x) = 0 := (hp.integral_comp he ψ).trans hψ
  refine le_trans ?_ ((square_function (euclidean g) (euclidean ψ) hψ').trans_eq ?_)
  · apply le_of_eq
    refine lintegral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [← hp.lintegral_comp_emb he (fun z => ENNReal.ofReal (‖∫ v, g (z + t • v) * ψ v‖ ^ 2))]
    congr 1
    refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← hp.integral_comp he (fun v => g (z.ofLp + t • v) * ψ v)]
    rfl
  · rw [← hp.lintegral_comp_emb he (fun z => ENNReal.ofReal (‖g z‖ ^ 2))]
    rfl

end Plane

section Pair

private abbrev Z := ℝ × (ℝ × ℝ)

private def μ : Measure Z :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

private def weight (u : Z) := ENNReal.ofReal u.1⁻¹

private def magnitude (g ψ : 𝓢(ℝ × ℝ, ℂ)) (u : Z) : ℝ≥0∞ :=
  ‖∫ v, g (u.2 + u.1 • v) * ψ v‖ₑ

private theorem magnitude_measurable (g ψ : 𝓢(ℝ × ℝ, ℂ)) : Measurable (magnitude g ψ) := by
  have hh : StronglyMeasurable (fun u : Z × (ℝ × ℝ) => g (u.1.2 + u.1.1 • u.2) * ψ u.2) :=
    ((g.continuous.comp (by fun_prop : Continuous
      (fun u : Z × (ℝ × ℝ) => u.1.2 + u.1.1 • u.2))).mul
        (ψ.continuous.comp continuous_snd)).stronglyMeasurable
  exact (hh.integral_prod_right' (ν := volume)).measurable.enorm

private theorem weight_measurable : Measurable weight := by unfold weight; fun_prop

private theorem integrate_weight (a : Z → ℝ≥0∞) (ha : Measurable a) :
    (∫⁻ u, a u * weight u ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), (∫⁻ z : ℝ × ℝ, a (t,z)) * ENNReal.ofReal t⁻¹ := by
  rw [μ, lintegral_prod (fun u => a u * weight u) (ha.mul weight_measurable).aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun t => ?_)
  exact lintegral_mul_const' (ENNReal.ofReal t⁻¹) (fun z => a (t,z)) ENNReal.ofReal_ne_top

private theorem edge_L2 (g ψ : 𝓢(ℝ × ℝ, ℂ)) (hψ : (∫ x, ψ x) = 0) :
    (∫⁻ u, magnitude g ψ u ^ 2 * weight u ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (√(cost (euclidean ψ))) * eLpNorm (⇑g) 2 volume := by
  rw [integrate_weight (fun u => magnitude g ψ u ^ 2) ((magnitude_measurable g ψ).pow_const _)]
  have he := square_plane g ψ hψ
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm] at he
  refine (ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg
      (cost_nonneg _) (by norm_num), Real.sqrt_eq_rpow,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      g.continuous.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]

private theorem pair_root (a b w : ℝ≥0∞) :
    (a ^ 2 * w) ^ (1 / 2 : ℝ) * (b ^ 2 * w) ^ (1 / 2 : ℝ) = a * b * w := by
  have hx (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one]
  have hn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ hn, ENNReal.mul_rpow_of_nonneg _ _ hn, hx, hx,
    mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ hn hn,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]

/-- Two disjoint plane edges, each carrying a fixed mean-zero Schwartz
kernel. The absolute value is taken at every center and scale. -/
theorem pair_bound (f g ψ χ : 𝓢(ℝ × ℝ, ℂ))
    (hψ : (∫ x, ψ x) = 0) (hχ : (∫ x, χ x) = 0) :
    (∫⁻ t in Ioi (0 : ℝ), (∫⁻ z : ℝ × ℝ,
      ‖∫ v, f (z + t • v) * ψ v‖ₑ * ‖∫ v, g (z + t • v) * χ v‖ₑ) * ENNReal.ofReal t⁻¹) ≤
    ENNReal.ofReal (√(cost (euclidean ψ)) * √(cost (euclidean χ))) *
      (eLpNorm (⇑f) 2 volume * eLpNorm (⇑g) 2 volume) := by
  have ha := magnitude_measurable f ψ
  have hb := magnitude_measurable g χ
  have hn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hcs := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (((ha.pow_const (2 : ℕ)).mul weight_measurable).aemeasurable)
    (((hb.pow_const (2 : ℕ)).mul weight_measurable).aemeasurable) hn hn (by norm_num)
  simp only [Pi.mul_apply] at hcs
  simp_rw [pair_root] at hcs
  rw [integrate_weight (fun u => magnitude f ψ u * magnitude g χ u) (ha.mul hb)] at hcs
  refine hcs.trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_mul_mul_comm]
  exact mul_le_mul' (edge_L2 f ψ hψ) (edge_L2 g χ hχ)

end Pair
end Entangled.Square
