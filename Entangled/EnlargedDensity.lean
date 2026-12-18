module

public import Entangled.Heat
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Enlarged reference densities in §§4.3 and 6.1

The normalized polynomial envelope allows a change of scale by a factor
controlled uniformly in the integration variable. Its moments also
dominate the Gaussian measure directions used in the heat argument.
-/

@[expose] public noncomputable section
namespace Entangled.Heat
open Real MeasureTheory Set

/-- The factor 5/2 gives total mass one on the real line. -/
def enlarged (t x : ℝ) : ℝ := ((5:ℝ)/2) / t * ((1+|x|/t)^6)⁻¹

theorem enlarged_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < enlarged t x := by
  unfold enlarged
  positivity

theorem enlarged_measurable : Measurable (Function.uncurry enlarged) := by
  unfold Function.uncurry enlarged
  fun_prop

theorem enlarged_rescale {t : ℝ} (ht : 0 < t) (x : ℝ) :
    enlarged t x = t⁻¹ * enlarged 1 (t⁻¹ • x) := by
  simp only [enlarged, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht, div_one]
  rw [mul_comm t⁻¹ |x|, ← div_eq_mul_inv]
  ring

theorem enlarged_integrable {t : ℝ} (ht : 0 < t) : Integrable (enlarged t) := by
  have hi : Integrable (enlarged 1) := by
    have hu : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(6:ℝ))) :=
      integrable_one_add_norm (by simp)
    have he (x : ℝ) : (1 + ‖x‖) ^ (-(6:ℝ)) = ((1 + |x|)^6)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.norm_eq_abs]
      norm_cast
    unfold enlarged
    simpa only [he, div_one] using hu.const_mul ((5:ℝ)/2)
  rw [show enlarged t = _ from funext (enlarged_rescale ht)]
  exact (hi.comp_smul (inv_ne_zero ht.ne')).const_mul _

private theorem half_mass :
    (∫ x in Ioi (0 : ℝ), ((1 + x)^6)⁻¹) = 1/5 := by
  have h : (∫ x in Ioi (1 : ℝ), x ^ (-(6:ℝ))) = 1/5 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  rw [← h, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Ioi (1 : ℝ)).indicator (fun x => x ^ (-(6:ℝ)))) 1]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : 0 < x
  · rw [indicator_of_mem (mem_Ioi.mpr hx),
      indicator_of_mem (mem_Ioi.mpr (lt_add_of_pos_right _ hx)), Real.rpow_neg (by positivity)]
    norm_cast
  · rw [indicator_of_notMem (mt mem_Ioi.mp hx), indicator_of_notMem]
    simpa using hx

theorem enlarged_mass {t : ℝ} (ht : 0 < t) : (∫ x, enlarged t x) = 1 := by
  have hu : (∫ x, enlarged 1 x) = 1 := by
    simp only [enlarged, div_one]
    rw [integral_const_mul, integral_comp_abs (f := fun x => ((1 + x)^6)⁻¹), half_mass]
    norm_num
  simp_rw [enlarged_rescale ht]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (enlarged 1) ht.le, hu]
  simp [ht.ne']

/-- The scale inequality needed before taking the cone supremum. -/
theorem enlarged_scale {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (x : ℝ) :
    enlarged t x ≤ (1+h/t) * enlarged (t+h) x := by
  have hv : 0 < t+h := by positivity
  have ha : 1 + |x|/(t+h) ≤ 1 + |x|/t :=
    add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg x) ht (le_add_of_nonneg_right hh)) _
  unfold enlarged
  rw [← mul_assoc, show (1+h/t) * (5/2/(t+h)) = 5/2/t by field_simp]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ha _)) (by positivity)


private theorem polynomial_gaussian (u : ℝ) :
    (1+u^2) * exp (-(u^2/4)) ≤ 4^8 * ((1+|u|)^6)⁻¹ := by
  have he : 1+|u| ≤ 4 * exp (u^2/32) := by
    nlinarith [Real.add_one_le_exp (u^2/32), sq_nonneg (|u|-4), sq_abs u]
  have hp : (1+|u|)^8 ≤ 4^8 * exp (u^2/4) := by
    refine (pow_le_pow_left₀ (by positivity) he 8).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring_nf
  rw [Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_trans ?_ hp
  convert mul_le_mul_of_nonneg_right
    (show 1+u^2 ≤ (1+|u|)^2 by nlinarith [sq_abs u, abs_nonneg u])
    (show 0 ≤ (1+|u|)^6 by positivity) using 1
  ring

/-- Gaussian reference measures with variance between t² and 2t²,
even after weighting by the squared logarithmic derivative. -/
theorem gaussian_moment_le_enlarged {α t : ℝ} (ha : 1 ≤ α) (ha' : α ≤ 2)
    (ht : 0 < t) (x : ℝ) :
    (1 + (x/(α*t))^2) * g (α*t^2) x ≤ 4^8 * enlarged t x := by
  have ha0 : 0 < α := by linarith
  have hd : t ≤ √(2 * π * (α*t^2)) := by
    exact (Real.sqrt_sq ht.le).symm.le.trans (sqrt_le_sqrt (by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [Real.two_le_pi])))
  have he : exp (-(x^2) / (2 * (α*t^2))) ≤ exp (-((x/t)^2/4)) := by
    rw [exp_le_exp, neg_div, neg_le_neg_iff, div_pow, div_div]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_right ha' (sq_nonneg t)]
  have hs : (x/(α*t))^2 ≤ (x/t)^2 := by
    rw [div_pow, div_pow]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    exact pow_le_pow_left₀ ht.le (le_mul_of_one_le_left ht.le ha) _
  have hg : g (α*t^2) x ≤ exp (-((x/t)^2/4)) / t :=
    (div_le_div_of_nonneg_left (exp_pos _).le ht hd).trans
      (div_le_div_of_nonneg_right he ht.le)
  calc
    _ ≤ (1+(x/t)^2) * (exp (-((x/t)^2/4)) / t) :=
      mul_le_mul (by gcongr) hg (g_pos (by positivity) x).le (by positivity)
    _ ≤ 4^8 * ((1+|x/t|)^6)⁻¹ / t := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (polynomial_gaussian _) ht.le
    _ ≤ 4^8 * enlarged t x := by
      rw [abs_div, abs_of_pos ht, enlarged, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_eq_mul_inv, mul_comm, div_eq_mul_inv (5/2 : ℝ)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (by norm_num)) (by positivity)

/-- Pointwise comparison for the unweighted Gaussian. -/
theorem gaussian_le_enlarged {α t : ℝ} (ha : 1 ≤ α) (ha' : α ≤ 2)
    (ht : 0 < t) (x : ℝ) :
    g (α*t^2) x ≤ 4^8 * enlarged t x := by
  have ha0 : 0 < α := by linarith
  exact (le_mul_of_one_le_left (g_pos (by positivity) x).le
    (le_add_of_nonneg_right (sq_nonneg _))).trans (gaussian_moment_le_enlarged ha ha' ht x)

end Entangled.Heat
