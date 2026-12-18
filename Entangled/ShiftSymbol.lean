module

public import Entangled.Transfer
public import Entangled.PiFourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# The Fourier transform of the shifted Gaussian test kernel

In §6.3, the odd kernel in each selected coordinate is the scaled derivative
of a Gaussian density. The even coordinates have twice its variance.
The sign and factors of π below follow Mathlib's negative-exponential
Fourier transform convention.
-/

@[expose] public noncomputable section
namespace Entangled.Heat
open MeasureTheory Real ProbabilityTheory
open scoped FourierTransform

/-- Characteristic function of the normal probability law, at frequency
`-2πξ`, expressed in the Fourier transform convention of §6.3. -/
theorem fourier_g {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    𝓕 (fun x => (g s x : ℂ)) ξ = Complex.exp (Complex.ofReal (-(2 * π ^ 2 * s * ξ ^ 2))) := by
  let v : NNReal := ⟨s, hs.le⟩
  have hv : v ≠ 0 := (show 0 < v from hs).ne'
  have hc := charFun_gaussianReal (μ := 0) (v := v) (-2 * π * ξ)
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul hv] at hc
  rw [Real.fourier_real_eq_integral_exp_smul, g_pdf hs]
  refine Eq.trans ?_ (hc.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    rw [Complex.real_smul, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  · congr 1
    rw [show (v : ℝ) = s from rfl]
    push_cast
    ring

private theorem g_deriv_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (deriv (g (t ^ 2))) := by
  have hs : 0 < t ^ 2 := by positivity
  refine ((g_integrable (show 0 < 2 * t ^ 2 by positivity)).const_mul (√2 / t)).mono'
    (show Continuous (deriv (g (t ^ 2))) from
      continuous_iff_continuousAt.mpr fun x => (g_spatial_second hs x).continuousAt).aestronglyMeasurable ?_
  filter_upwards with x
  have h₁ := odd_multiplier_bound ht x
  rw [abs_div, abs_of_pos (g_pos (by positivity) x), div_le_iff₀ (g_pos (by positivity) x),
    h, Real.sqrt_sq ht.le, abs_mul, abs_of_pos ht] at h₁
  rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm]
  exact h₁

/-- The selected multiplier has a positive factor of `2πi`, since the
derivative is the spatial derivative of the Gaussian. -/
theorem fourier_h {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    𝓕 (fun x => (h (t ^ 2) x : ℂ)) ξ =
      2 * (π : ℂ) * Complex.I * ↑(t * ξ) * Complex.exp (Complex.ofReal (-(2 * π ^ 2 * (t * ξ) ^ 2))) := by
  let f : ℝ → ℂ := fun x => ↑(g (t ^ 2) x)
  have hs : 0 < t ^ 2 := by positivity
  have hd (x : ℝ) : HasDerivAt f (↑(deriv (g (t ^ 2)) x)) x :=
    (g_spatial hs x).differentiableAt.hasDerivAt.ofReal_comp
  have hder : deriv f = fun x => ↑(deriv (g (t ^ 2)) x) :=
    funext fun x => (hd x).deriv
  have hi : Integrable (deriv f) := by
    rw [hder]
    exact (g_deriv_integrable ht).ofReal
  have he : (fun x => (h (t ^ 2) x : ℂ)) = (t : ℂ) • deriv f := by
    funext x
    rw [h, Real.sqrt_sq ht.le, Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul, hder]
  have sm : 𝓕 ((t : ℂ) • deriv f) ξ = (t : ℂ) * 𝓕 (deriv f) ξ := by
    rw [fourier_real_eq_integral_exp_smul, fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [he, sm,
    Real.fourier_deriv ((g_integrable hs).ofReal) (fun x => (hd x).differentiableAt) hi]
  dsimp only
  rw [smul_eq_mul, show 𝓕 f ξ = _ from fourier_g hs ξ]
  rw [show 2 * π ^ 2 * t ^ 2 * ξ ^ 2 = 2 * π ^ 2 * (t * ξ) ^ 2 by ring]
  push_cast
  ring

end Entangled.Heat

namespace Entangled.Transfer
open MeasureTheory Real
open scoped FourierTransform

variable {V : Type} [Fintype V]

/-- Factorisation of the Euclidean Fourier integral in product coordinates. -/
theorem piFourier_prod (f : V → ℝ → ℂ) (ξ : V → ℝ) :
    piFourier (fun x => ∏ i, f i (x i)) ξ = ∏ i, 𝓕 (f i) (ξ i) := by
  rw [piFourier, Real.fourier_eq',
    ← (PiLp.volume_preserving_toLp V).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  let g (i : V) (x : ℝ) :=
    Complex.exp (Complex.ofReal (-2 * π * x * ξ i) * Complex.I) * f i x
  have he (i : V) : 𝓕 (f i) (ξ i) = ∫ x, g i x := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    rfl
  simp_rw [he]
  rw [← integral_fintype_prod_volume_eq_prod g]
  apply integral_congr_ae
  filter_upwards with x
  simp only [g, smul_eq_mul, Finset.prod_mul_distrib, ← Complex.exp_sum,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 2
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm, mul_assoc, mul_left_comm]

open Classical
variable [DecidableEq V]

/-- At every positive scale the Gaussian product in Proposition 3 has
the multiplier used for the dyadic frequency partition of §6.3. -/
theorem piFourier_kernel (P : Set V) {t : ℝ} (ht : 0 < t) (ξ : V → ℝ) :
    piFourier (fun x => (kernel P t x : ℂ)) ξ = Heat.q P.toFinset (t • ξ) := by
  let f (i : V) (x : ℝ) : ℂ := ↑(if i ∈ P then Heat.h (t^2) x else Heat.g (2*t^2) x)
  have he : (fun x => (kernel P t x : ℂ)) = fun x => ∏ i, f i (x i) := by
    funext x
    simp only [kernel, Complex.ofReal_prod, f]
  let a (i : V) := 2 * (π : ℂ) * Complex.I * ((t * ξ i : ℝ) : ℂ)
  let d (c : ℝ) (i : V) := Complex.ofReal (-(c * π ^ 2 * (t * ξ i)^2))
  have ho : (∏ i ∈ P.toFinset, 𝓕 (f i) (ξ i)) =
      (∏ i ∈ P.toFinset, a i) * Complex.exp (∑ i ∈ P.toFinset, d 2 i) := by
    rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have h : i ∈ P := Set.mem_toFinset.mp hi
    simp only [f, ite_eq_left h, Heat.fourier_h ht, a, d]
  have hg : (∏ i ∈ P.toFinsetᶜ, 𝓕 (f i) (ξ i)) =
      Complex.exp (∑ i ∈ P.toFinsetᶜ, d 4 i) := by
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    have h : i ∉ P := by simpa using hi
    simp only [f, ite_eq_right h, Heat.fourier_g (show 0 < 2*t^2 by positivity), d]
    congr 2
    ring
  rw [he, piFourier_prod, ← Finset.prod_mul_prod_compl P.toFinset, ho, hg,
    mul_assoc, ← Complex.exp_add]
  unfold Heat.q
  congr 2
  simp only [d, Heat.decay, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  push_cast
  ring

omit [DecidableEq V] in
/-- Fourier scaling for an L¹-normalised dilation in product coordinates. -/
theorem piFourier_dilate (f : (V → ℝ) → ℂ) {T : ℝ} (hT : 0 < T) (ξ : V → ℝ) :
    piFourier (fun x => ((T ^ Fintype.card V)⁻¹ : ℝ) • f (T⁻¹ • x)) ξ =
      piFourier f (T • ξ) := by
  let ξ' : EuclideanSpace ℝ V := WithLp.toLp 2 ξ
  let g (x : EuclideanSpace ℝ V) :=
    Complex.exp (Complex.ofReal (-2 * π * inner ℝ x ξ') * Complex.I) •
      f (T⁻¹ • WithLp.ofLp x)
  rw [piFourier, piFourier, Real.fourier_eq', Real.fourier_eq']
  calc
    _ = (T ^ Fintype.card V)⁻¹ • ∫ x, g x := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with x
      exact smul_comm _ _ _
    _ = ∫ v : EuclideanSpace ℝ V, g (T • v) := by
      rw [Measure.integral_comp_smul_of_nonneg volume g T (hR := hT.le)]
      simp
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      change Complex.exp (Complex.ofReal (-2 * π * inner ℝ (T • x) ξ') * Complex.I) •
        f (T⁻¹ • T • WithLp.ofLp x) =
        Complex.exp (Complex.ofReal (-2 * π * inner ℝ x (T • ξ')) * Complex.I) • f (WithLp.ofLp x)
      rw [inv_smul_smul₀ hT.ne', real_inner_smul_left, real_inner_smul_right]

end Entangled.Transfer
