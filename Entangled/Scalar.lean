module

public import Entangled.Variance

@[expose] public section

/-!
# Scalar Bellman estimate for two edges

Let u be the conditional mean of the first input's modulus and c the ratio of
the smaller to the larger support. The positive weight x = u + c follows
the first input. The entropy term controls changes of the weight, while
the other two terms give the two variances with reciprocal weights.
Only the conditional means and a bound K on growth in one step enter
the proof. The two child variables may be correlated.
-/

noncomputable section
namespace Entangled
open Finset

def scalarPotential (K c u : ℝ) (a b : ℂ) : ℝ :=
  20 * (K + 1) * ((u + c) * Real.log ((u + c) / c)) +
    2 * (‖a‖ ^ 2 / (u + c)) + 2 * ((u + c) * ‖b‖ ^ 2)

def scalarCost (K : ℝ) : ℝ := 40 * (K + 1) + 4

theorem measurable_scalarPotential (K c : ℝ) :
    Measurable (fun z : ℝ × ℂ × ℂ ↦ scalarPotential K c z.1 z.2.1 z.2.2) := by
  unfold scalarPotential
  fun_prop

theorem scalar_log {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : 1 ≤ Real.log (4/c) := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at hh
  have hl : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  exact hl.trans (Real.log_le_log (by norm_num) (le_div_iff₀ hc |>.mpr (by linarith)))

theorem scalar_lower {K c u : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hu : 0 ≤ u) (a b : ℂ) :
    0 ≤ scalarPotential K c u a b := by
  have hlog : 0 ≤ Real.log ((u + c) / c) := Real.log_nonneg ((one_le_div₀ hc).mpr (by linarith))
  unfold scalarPotential
  positivity

theorem scalar_upper {K c u v : ℝ} {a b : ℂ} (hK : 1 ≤ K) (hc : 0 < c)
    (hc1 : c ≤ 1) (hu1 : u ≤ 1) (ha : ‖a‖ ≤ u) (hb : ‖b‖ ≤ v) (hv1 : v ≤ 1) :
    scalarPotential K c u a b ≤ (scalarCost K * Real.log (4/c)) * u + (2*c)*v := by
  have hu := (norm_nonneg _).trans ha
  have hv := (norm_nonneg _).trans hb
  have hx : 0 < u + c := by positivity
  have hp : ‖a‖ ^ 2 / (u + c) ≤ u := (div_le_iff₀ hx).mpr (by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2, mul_nonneg hu hc.le])
  have hb' : (u + c) * ‖b‖ ^ 2 ≤ u + c * v := by
    have h : ‖b‖ ^ 2 ≤ v := by nlinarith [norm_nonneg b]
    nlinarith [mul_le_mul_of_nonneg_left h hx.le, mul_le_mul_of_nonneg_left hv1 hu]
  have hl : c * Real.log ((u + c) / c) ≤ u := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hc)) hc.le
    rw [mul_sub, mul_div_cancel₀ _ hc.ne'] at h
    linarith
  have hlog := scalar_log hc hc1
  have hcompare : Real.log ((u + c) / c) ≤ Real.log (4/c) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hc.le)
  have he : (u + c) * Real.log ((u + c) / c) ≤ 2 * Real.log (4/c) * u := by
    nlinarith [mul_le_mul_of_nonneg_left hcompare hu, mul_le_mul_of_nonneg_left hlog hu]
  unfold scalarPotential scalarCost
  linarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 20 * (K + 1)),
    mul_le_mul_of_nonneg_left hlog hu]

private theorem entropy_sqrt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt y - Real.sqrt x) ^ 2 ≤ y * Real.log (y / x) - y + x := by
  have hl := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / Real.sqrt y by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hx.le, Real.log_sqrt hy.le] at hl
  have hm := mul_le_mul_of_nonneg_right hl hy.le
  have he : Real.sqrt x / Real.sqrt y * y = Real.sqrt x * Real.sqrt y := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity : Real.sqrt y ≠ 0),
      mul_assoc, Real.mul_self_sqrt hy.le]
  rw [sub_mul _ 1, he] at hm
  rw [Real.log_div hy.ne' hx.ne']
  nlinarith [Real.sq_sqrt hy.le, Real.sq_sqrt hx.le]

private theorem entropy_loss {x y c K : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hK : 1 ≤ K) (hyx : y ≤ K*x) :
    10 * ((y - x)^2 / x) ≤ 20 * (K+1) *
      (y * Real.log (y/c) - x * Real.log (x/c) - (1 + Real.log (x/c)) * (y-x)) := by
  have hs : (Real.sqrt y + Real.sqrt x) ^ 2 ≤ 2 * (K + 1) * x := by
    nlinarith [Real.sq_sqrt hy.le, Real.sq_sqrt hx.le, sq_nonneg (Real.sqrt y - Real.sqrt x)]
  have he : (y - x)^2 / x ≤ 2 * (K+1) * (Real.sqrt y - Real.sqrt x)^2 := by
    rw [div_le_iff₀ hx, show y - x = (Real.sqrt y + Real.sqrt x) * (Real.sqrt y - Real.sqrt x)
      by nlinarith [Real.sq_sqrt hy.le, Real.sq_sqrt hx.le], mul_pow]
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.sqrt y - Real.sqrt x))]
  have hl := entropy_sqrt hx hy
  rw [Real.log_div hy.ne' hx.ne'] at hl
  rw [Real.log_div hy.ne' hc.ne', Real.log_div hx.ne' hc.ne']
  linarith [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 2 * (K+1))]

private theorem perspective_lip {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a A : ℂ)
    (ha : ‖a‖ ≤ y) (hA : ‖A‖ ≤ x) :
    |‖a‖^2 / y - ‖A‖^2 / x| ≤ 2 * ‖a - A‖ + |y - x| := by
  have ha' := (div_le_one hy).mpr ha
  have hA' := (div_le_one hx).mpr hA
  have h1 : (‖a‖ / y + ‖A‖ / x) ≤ 2 := by linarith
  have h2 : (‖a‖ / y) * (‖A‖ / x) ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) hA').trans ha'
  calc
    _ = |(‖a‖ / y + ‖A‖ / x) * (‖a‖ - ‖A‖) - (‖a‖/y) * (‖A‖/x) * (y-x)| := by
      congr 1
      field_simp
      ring
    _ ≤ _ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ ‖a‖/y + ‖A‖/x by positivity),
        abs_of_nonneg (show 0 ≤ ‖a‖/y * (‖A‖/x) by positivity)]
      exact add_le_add (mul_le_mul h1 (abs_norm_sub_norm_le a A) (abs_nonneg _) zero_le_two)
        (mul_le_of_le_one_left (abs_nonneg _) h2)

private theorem perspective_loss {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (a A : ℂ) (ha : ‖a‖ ≤ y) (hA : ‖A‖ ≤ x) :
    ‖a - A‖ ^ 2 / x + 2 / x * (‖a‖^2 - ‖A‖^2 - ‖a - A‖^2) -
      2 * ‖A‖^2 / x^2 * (y - x) ≤
      2 * (‖a‖^2 / y) - 2 * (‖A‖^2 / x) + 6 * ((y - x)^2 / x) := by
  have h : (y - x) * (‖a‖^2 / y - ‖A‖^2 / x) ≤ |y - x| * (2 * ‖a - A‖ + |y - x|) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (perspective_lip hx hy a A ha hA) (abs_nonneg _)
  have he : x * (‖a‖ ^ 2 / y) =
      ‖a‖^2 - (y - x) * (‖a‖^2 / y) := by
    rw [sub_mul, mul_div_cancel₀ _ hy.ne']; ring
  apply (mul_le_mul_iff_right₀ hx).mp
  have hp := sq_nonneg (‖a - A‖ - 2 * |y - x|)
  rw [sub_sq, mul_pow, sq_abs] at hp
  have hineq : 2 * ((y - x) * (‖a‖^2 / y - ‖A‖^2 / x)) ≤ ‖a - A‖^2 + 6 * (y - x)^2 := by
    nlinarith [sq_abs (y-x)]
  have hid : x * (‖A‖ ^ 2 / x) = ‖A‖^2 := mul_div_cancel₀ _ hx.ne'
  have hid' : x * (2 * ‖A‖^2 / x^2) = 2 * (‖A‖^2 / x) := by field_simp
  rw [mul_sub, mul_add, mul_div_cancel₀ _ hx.ne', ← mul_assoc, mul_div_cancel₀ _ hx.ne',
    ← mul_assoc, hid', mul_add x, mul_sub x, mul_left_comm x 2, he, mul_left_comm x 2, hid,
    mul_left_comm x 6, mul_div_cancel₀ _ hx.ne']
  linarith

private theorem weighted_loss {x y : ℝ} (hx : 0 < x) (b B : ℂ)
    (hb : ‖b‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    x * ‖b - B‖ ^ 2 + 2 * x * (‖b‖^2 - ‖B‖^2 - ‖b - B‖^2) + 2 * ‖B‖^2 * (y - x) ≤
      2 * (y * ‖b‖^2) - 2 * (x * ‖B‖^2) + 4 * ((y - x)^2 / x) := by
  have h : |‖b‖^2 - ‖B‖^2| ≤ 2 * ‖b - B‖ := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ ‖b‖ + ‖B‖ by positivity)]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le b B) (abs_nonneg _) zero_le_two
  have he : -(y - x) * (‖b‖^2 - ‖B‖^2) ≤ |y - x| * (2 * ‖b - B‖) := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hs : 4 * |y - x| * ‖b - B‖ ≤ x * ‖b - B‖^2 + 4 * ((y - x)^2 / x) := by
    apply (mul_le_mul_iff_right₀ hx).mp
    rw [mul_add x, mul_left_comm x 4, mul_div_cancel₀ _ hx.ne']
    have hh := sq_nonneg (x * ‖b - B‖ - 2 * |y - x|)
    rw [sub_sq, mul_pow, mul_pow, sq_abs] at hh
    linarith
  linarith

private theorem scalar_point {x y c K : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hK : 1 ≤ K) (hyx : y ≤ K*x)
    (a b A B : ℂ) (ha : ‖a‖ ≤ y) (hb : ‖b‖ ≤ 1) (hA : ‖A‖ ≤ x) (hB : ‖B‖ ≤ 1) :
    ‖a - A‖^2 / x + x * ‖b - B‖^2 +
      2 / x * (‖a‖^2 - ‖A‖^2 - ‖a - A‖^2) +
      2 * x * (‖b‖^2 - ‖B‖^2 - ‖b - B‖^2) +
      (20 * (K+1) * (1 + Real.log (x/c)) + 2 * ‖B‖^2 - 2 * ‖A‖^2 / x^2) * (y-x) ≤
      scalarPotential K c (y-c) a b - scalarPotential K c (x-c) A B := by
  unfold scalarPotential
  rw [sub_add_cancel, sub_add_cancel]
  linarith only [entropy_loss hx hy hc hK hyx, perspective_loss hx hy a A ha hA,
    weighted_loss (y := y) hx b B hb hB]

/-- One step of the scalar Bellman inequality. The local form need only
satisfy the centered Cauchy–Schwarz bound. No factorization of w is used. -/
theorem scalar_step {D : Type*} [Fintype D] (w : D → ℝ) (hw : ∀ d, 0 ≤ w d)
    (hp : ∑ d, w d = 1) {K c u : ℝ} {A B : ℂ} (v : D → ℝ) (a b : D → ℂ)
    (hK : 1 ≤ K) (hc : 0 < c) (hA : ‖A‖ ≤ u) (hB : ‖B‖ ≤ 1)
    (ha : ∀ d, ‖a d‖ ≤ v d) (hb : ∀ d, ‖b d‖ ≤ 1) (hv : ∀ d, v d ≤ K * u)
    (hm : ∑ d, w d * v d = u) (hma : ∑ d, w d • a d = A) (hmb : ∑ d, w d • b d = B)
    {r : ℝ} (hr : r ^ 2 ≤ (∑ d, w d * ‖a d - A‖ ^ 2) * (∑ d, w d * ‖b d - B‖ ^ 2)) :
    r ≤ (∑ d, w d * scalarPotential K c (v d) (a d) (b d)) - scalarPotential K c u A B := by
  let x := u+c
  let y (d : D) := v d + c
  have hx : 0 < x := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans hA) hc
  have hy (d : D) : 0 < y d := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (ha d)) hc
  let L := 20 * (K+1) * (1 + Real.log (x/c)) + 2 * ‖B‖^2 - 2 * ‖A‖^2 / x^2
  let Da (d : D) := ‖a d‖^2 - ‖A‖^2 - ‖a d - A‖^2
  let Db (d : D) := ‖b d‖^2 - ‖B‖^2 - ‖b d - B‖^2
  have hDa : ∑ d, w d * Da d = 0 := by
    unfold Da
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul, variance_identity w hp a A hma,
      sub_self]
  have hDb : ∑ d, w d * Db d = 0 := by
    unfold Db
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul, variance_identity w hp b B hmb,
      sub_self]
  have hyx : ∑ d, w d * (y d - x) = 0 := by
    unfold x y
    simp_rw [add_sub_add_right_eq_sub, mul_sub, sum_sub_distrib, ← sum_mul, hp, hm, one_mul, sub_self]
  have hpoint (d : D) : ‖a d - A‖^2 / x + x * ‖b d - B‖^2 + 2 / x * Da d +
      2 * x * Db d + L * (y d - x) ≤
      scalarPotential K c (v d) (a d) (b d) - scalarPotential K c u A B := by
    have H := scalar_point hx (hy d) hc hK
      (show y d ≤ K * x by unfold y x; nlinarith [hv d]) (a d) (b d) A B
      ((ha d).trans (le_add_of_nonneg_right hc.le)) (hb d)
      (hA.trans (le_add_of_nonneg_right hc.le)) hB
    simpa only [y, x, add_sub_cancel_right] using H
  let Va := ∑ d, w d * ‖a d - A‖^2
  let Vb := ∑ d, w d * ‖b d - B‖^2
  have hVa : 0 ≤ Va := sum_nonneg fun d _ ↦ mul_nonneg (hw d) (sq_nonneg _)
  have hVb : 0 ≤ Vb := sum_nonneg fun d _ ↦ mul_nonneg (hw d) (sq_nonneg _)
  have hsum : Va / x + x * Vb ≤
      (∑ d, w d * scalarPotential K c (v d) (a d) (b d)) - scalarPotential K c u A B := by
    have H := sum_le_sum (s := univ) (fun d _ ↦ mul_le_mul_of_nonneg_left (hpoint d) (hw d))
    simp only [mul_add (w _), mul_sub (w _) (scalarPotential ..), ← mul_div_assoc,
      mul_left_comm (w _) x, mul_left_comm (w _) (2/x), mul_left_comm (w _) (2*x),
      mul_left_comm (w _) L, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div,
      ← sum_mul, hp, one_mul, hDa, hDb, hyx, mul_zero, add_zero] at H
    exact H
  apply le_trans _ hsum
  refine le_of_sq_le_sq (hr.trans ?_) (by positivity)
  have he : Va * Vb = Va / x * (x * Vb) := by field_simp
  change Va * Vb ≤ _
  rw [he]
  rw [sq]
  exact mul_le_mul (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)

end Entangled
