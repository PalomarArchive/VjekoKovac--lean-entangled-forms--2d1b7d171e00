module

public import Entangled.ExponentialFourier
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

/-!
# The wavelet estimate on Schwartz inputs

The exponential wavelet has a jump at zero. We establish Plancherel for
its convolution with a Schwartz function using Fourier inversion and the
sesquilinear Fubini identity from mathlib. The argument for the scalar
Plancherel identity adapts `SchwartzMap.integral_sesq_fourier_eq` and
`SchwartzMap.integral_norm_sq_fourier` from mathlib's
`Analysis/Distribution/SchwartzSpace/Fourier.lean` (Apache 2.0).
-/

noncomputable section
namespace Entangled.Exponential

open MeasureTheory Set Real Module
open scoped FourierTransform SchwartzMap ENNReal InnerProductSpace Convolution

private theorem square_integrable_of_bounded {f : ℝ → ℂ} (hf : Integrable f)
    (C : ℝ) (hc : ∀ x, ‖f x‖ ≤ C) : Integrable (fun x => ‖f x‖ ^ 2) := by
  simp_rw [sq]
  exact hf.norm.mul_bdd hf.norm.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hc x))

private theorem plancherel_L1 (f : ℝ → ℂ) (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable (𝓕 f : ℝ → ℂ)) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) =
      ∫⁻ ξ, ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2) := by
  have inv := hc.fourierInv_fourier_eq hf hF
  have he₀ (g : ℝ → ℂ) (hg : Integrable g) :
      (∫ ξ, ⟪𝓕 f ξ, g ξ⟫_ℂ) = ∫ x, ⟪f x, 𝓕⁻ g x⟫_ℂ := by
    simpa using! VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
      (innerSL ℂ) (L := innerₗ ℝ) continuous_fourierChar continuous_inner hf hg
  have he := he₀ _ hF
  rw [inv] at he
  have hnorm : (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
    apply Complex.ofRealLI.injective
    simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using he
  have hsq := square_integrable_of_bounded hF _ (Real.norm_fourier_le_integral_norm f)
  have ho : Integrable (fun x => ‖f x‖ ^ 2) := by
    apply square_integrable_of_bounded hf (∫ ξ, ‖𝓕 f ξ‖)
    intro x
    conv_lhs => rw [← inv, Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  rw [← ofReal_integral_eq_lintegral_ofReal ho (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ => sq_nonneg _), hnorm]

/-- Reflection and dilation, with the Jacobian included. -/
def D (t x : ℝ) : ℂ := |(-t)⁻¹| • K ((-t)⁻¹ * x)

theorem integrable_D {t : ℝ} (ht : 0 < t) : Integrable (D t) := by
  have h := (integrable_comp_smul_iff volume K (inv_ne_zero (neg_ne_zero.mpr ht.ne'))).mpr K_integrable
  exact h.smul |(-t)⁻¹|

theorem integral_D {t : ℝ} (ht : 0 < t) (f : ℝ → ℂ) :
    (∫ x, D t x * f x) = ∫ v, K v * f ((-t) * v) := by
  have hc := Measure.integral_comp_smul volume
    (fun x : ℝ => K ((-t)⁻¹ • x) * f x) (-t)
  simp only [inv_mul_cancel_left₀ (neg_ne_zero.mpr ht.ne'), finrank_self, pow_one, smul_eq_mul] at hc
  rw [hc, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [D, smul_mul_assoc]

theorem fourier_D {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    𝓕 (D t) ξ = 𝓕 K (-t * ξ) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  simp only [Circle.smul_def, smul_eq_mul]
  simp_rw [mul_comm _ (D t _), mul_comm _ (K _)]
  rw [integral_D ht (fun x => (Real.fourierChar (-(x * ξ)) : ℂ))]
  simp only [mul_assoc, mul_left_comm]

def wave (f : ℝ → ℂ) (t z : ℝ) : ℂ := ∫ s, f (z + t * s) * (W s : ℂ)

theorem wave_eq (f : ℝ → ℂ) {t : ℝ} (ht : 0 < t) :
    wave f t = D t ⋆[ContinuousLinearMap.mul ℂ ℂ] f := by
  funext z
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [integral_D ht (fun x => f (z - x))]
  simp only [wave, K, neg_mul, sub_neg_eq_add, mul_comm (↑(W _) : ℂ)]

theorem single_scale (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    (∫⁻ z : ℝ, ENNReal.ofReal (‖wave f t z‖ ^ 2)) =
      ∫⁻ ξ : ℝ, ENNReal.ofReal (‖𝓕 K (-t * ξ)‖ ^ 2) * ENNReal.ofReal (‖(𝓕 f) ξ‖ ^ 2) := by
  let h := wave f t
  have hh : Integrable h := by
    rw [show h = _ from wave_eq f ht]
    exact (integrable_D ht).integrable_convolution _ f.integrable
  have hc : Continuous h := by
    rw [show h = _ from wave_eq f ht]
    refine BddAbove.continuous_convolution_right_of_integrable _ ?_ (integrable_D ht) f.continuous
    exact ⟨SchwartzMap.seminorm ℝ 0 0 f, fun _ ⟨x, hx⟩ =>
      hx ▸ SchwartzMap.norm_le_seminorm ℝ f x⟩
  have he : (𝓕 h : ℝ → ℂ) = fun ξ => 𝓕 K (-t * ξ) * (𝓕 f) ξ := by
    funext ξ
    rw [show h = _ from wave_eq f ht,
      Real.fourier_mul_convolution_eq (integrable_D ht) f.integrable, fourier_D ht]
    rfl
  have hF : Integrable (𝓕 h : ℝ → ℂ) := by
    rw [he]
    refine (𝓕 f).integrable.bdd_mul (c := ∫ x, ‖K x‖) ?_ ?_
    · exact (continuous_fourier_K.comp (by fun_prop : Continuous
        (fun ξ : ℝ => -t * ξ))).aestronglyMeasurable
    · exact ae_of_all _ fun _ => Real.norm_fourier_le_integral_norm K _
  change (∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2)) = _
  rw [plancherel_L1 h hc hh hF, he]
  simp_rw [norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

theorem norm_sq_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast]
  rw [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  simp_rw [ENNReal.rpow_two]

theorem square_schwartz (f : 𝓢(ℝ, ℂ)) :
    (∫⁻ t in Ioi (0 : ℝ), (∫⁻ z : ℝ, ‖wave f t z‖ₑ ^ 2) *
      ENNReal.ofReal t⁻¹) ≤ eLpNorm (⇑f) 2 volume ^ 2 := by
  let a := fun (t ξ : ℝ) => ENNReal.ofReal (‖𝓕 K (-t * ξ)‖ ^ 2) * ENNReal.ofReal t⁻¹
  let b := fun ξ : ℝ => ENNReal.ofReal (‖(𝓕 f) ξ‖ ^ 2)
  have hc := continuous_fourier_K
  have hd : Continuous (⇑(𝓕 f : 𝓢(ℝ, ℂ))) := (𝓕 f).continuous
  have hb : Measurable b := by unfold b; fun_prop
  have hm : Measurable (Function.uncurry (fun t ξ => a t ξ * b ξ)) := by
    unfold Function.uncurry a
    fun_prop
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ξ, a t ξ * b ξ := by
      refine setLIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      dsimp only
      simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2, single_scale f ht]
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr_ae (ae_of_all _ fun ξ => mul_right_comm _ _ _)
    _ = ∫⁻ ξ, ∫⁻ t in Ioi (0 : ℝ), a t ξ * b ξ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ ξ, b ξ := by
      refine lintegral_mono fun ξ => ?_
      rw [lintegral_mul_const' _ _ (by unfold b; exact ENNReal.ofReal_ne_top)]
      exact mul_le_of_le_one_left' (ray_bound ξ)
    _ = _ := by
      unfold b
      rw [← Square.plancherel f, norm_sq_eq (f.memLp 2 volume)]
      simp_rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

end Entangled.Exponential
