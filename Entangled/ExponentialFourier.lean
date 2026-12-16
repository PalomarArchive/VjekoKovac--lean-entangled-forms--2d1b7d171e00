module

public import Entangled.ExponentialDef
public import Entangled.Square

@[expose] public section

/-!
# Fourier multiplier of the odd exponential

Direct integration of the two half-lines gives the multiplier
`-i a / (1 + a²)` at angular frequency `a`. We use the small- and
large-frequency bounds separately so that the scale estimate follows
from the same radial integral as for Schwartz kernels.
-/

noncomputable section
namespace Entangled.Exponential
open MeasureTheory Set Real
open scoped FourierTransform ENNReal

/-- Complex-valued version of the kernel for the Fourier transform. -/
def K (x : ℝ) : ℂ := W x

theorem K_integrable : Integrable K := integrable_W_complex

private def osc (a x : ℝ) : ℂ := Complex.exp (-(a : ℂ) * Complex.I * x) * K x

private theorem osc_integrable (a : ℝ) : Integrable (osc a) := by
  apply K_integrable.bdd_mul (c := 1)
  · apply Continuous.aestronglyMeasurable
    fun_prop
  · filter_upwards with x
    simp [Complex.norm_exp, Complex.mul_re]

private theorem positive_half (a : ℝ) :
    (∫ x in Ioi 0, osc a x) = -1 / (-1 - (a : ℂ) * Complex.I) / 2 := by
  let c : ℂ := -1 - (a : ℂ) * Complex.I
  have hc : c.re < 0 := by simp [c]
  have h : EqOn (osc a) (fun x => Complex.exp (c * x) / 2) (Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    simp only [osc, K, W, ite_eq_left hx'.le, one_mul, abs_of_pos hx',
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_exp, Complex.ofReal_neg,
      ← mul_div_assoc, ← Complex.exp_add]
    congr 2
    unfold c
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_div,
    integral_exp_mul_complex_Ioi hc]
  simp [c]

private theorem negative_half (a : ℝ) :
    (∫ x in Iio 0, osc a x) = -(1 / (1 - (a : ℂ) * Complex.I) / 2) := by
  let c : ℂ := 1 - (a : ℂ) * Complex.I
  have hc : 0 < c.re := by simp [c]
  have h : EqOn (osc a) (fun x => -(Complex.exp (c * x) / 2)) (Iio 0) := by
    intro x hx
    have hx' : x < 0 := hx
    simp only [osc, K, W, ite_eq_right hx'.not_ge, neg_one_mul, abs_of_neg hx', neg_neg,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_exp,
      mul_neg, ← mul_div_assoc, ← Complex.exp_add]
    rw [neg_div]
    congr 3
    unfold c
    ring
  rw [setIntegral_congr_fun measurableSet_Iio h, ← integral_Iic_eq_integral_Iio,
    integral_neg, integral_div, integral_exp_mul_complex_Iic hc]
  simp [c]

private theorem osc_integral (a : ℝ) :
    (∫ x, osc a x) = -(a : ℂ) * Complex.I / (↑(1 + a ^ 2 : ℝ) : ℂ) := by
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi (osc_integrable a), compl_Ioi,
    integral_Iic_eq_integral_Iio, positive_half, negative_half]
  have hn : (-1 - (a : ℂ) * Complex.I) ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  have hp : (1 - (a : ℂ) * Complex.I) ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  have hr : (↑(1 + a ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp
  push_cast
  ring_nf
  rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
  ring

theorem fourier_K (ξ : ℝ) :
    𝓕 K ξ = -(↑(2 * π * ξ : ℝ) : ℂ) * Complex.I / (↑(1 + (2 * π * ξ) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← osc_integral]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [osc, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem norm_fourier_K (ξ : ℝ) :
    ‖𝓕 K ξ‖ = |2 * π * ξ| / (1 + (2 * π * ξ) ^ 2) := by
  rw [fourier_K, norm_div, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity :
      0 < 1 + (2 * π * ξ) ^ 2)]

theorem continuous_fourier_K : Continuous (𝓕 K : ℝ → ℂ) := by
  have he : (𝓕 K : ℝ → ℂ) =
      fun ξ => -(↑(2 * π * ξ : ℝ) : ℂ) * Complex.I / (↑(1 + (2 * π * ξ) ^ 2 : ℝ) : ℂ) :=
    funext fourier_K
  rw [he]
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  exact fun _ => Complex.ofReal_ne_zero.mpr (by positivity)

/-- The square integral on each frequency ray, including frequency zero. -/
theorem ray_bound (ξ : ℝ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 K (-t * ξ)‖ ^ 2) * ENNReal.ofReal t⁻¹) ≤ 1 := by
  by_cases hx : ξ = 0
  · simp [hx, norm_fourier_K]
  have hr : 0 < |2 * π * ξ| := abs_pos.mpr (mul_ne_zero (by positivity) hx)
  have he (t : ℝ) (ht : 0 < t) :
      ‖𝓕 K (-t * ξ)‖ = (t * |2 * π * ξ|) / (1 + (t * |2 * π * ξ|) ^ 2) := by
    rw [norm_fourier_K, ← sq_abs (2 * π * (-t * ξ)),
      show 2 * π * (-t * ξ) = -t * (2 * π * ξ) by ring, abs_mul, abs_neg, abs_of_pos ht]
  refine le_trans (Square.radial_bound (A := 1) (B := 1) hr
    (fun t => ‖𝓕 K (-t * ξ)‖) (fun t => norm_nonneg (𝓕 K (-t * ξ))) ?_ ?_) (by norm_num)
  · intro t ht
    rw [he t ht, one_mul]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  · intro t ht
    rw [he t ht, ← mul_div_assoc, ← sq, div_le_one (by positivity)]
    exact le_add_of_nonneg_left zero_le_one

end Entangled.Exponential
