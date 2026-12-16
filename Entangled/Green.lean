module

public import Entangled.ExponentialDef
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A one-dimensional Green function and its odd derivative

Let P(x)=exp(−|x|)/2. With the convention a(x+s) in the convolution,
the smoothed input has derivative given by the odd kernel W and second
derivative equal to the smoothed input minus the input. We prove both
identities by the fundamental theorem of calculus on the two half-lines.
-/

noncomputable section
namespace Entangled.Green
open MeasureTheory Real Set Filter Exponential
open scoped ENNReal Topology

def P (s : ℝ) : ℝ := Real.exp (-|s|) / 2

def smooth (a : ℝ → ℂ) (x : ℝ) := ∫ s : ℝ, a (x+s) * (P s : ℂ)
def odd (a : ℝ → ℂ) (x : ℝ) := ∫ s : ℝ, a (x+s) * (W s : ℂ)

theorem integrable_P : Integrable (fun s => (P s : ℂ)) :=
  (integrable_exp_abs.div_const 2).ofReal

private def plus (a : ℝ → ℂ) (x : ℝ) : ℂ :=
  (exp x : ℂ) * ∫ s in Ioi x, a s * (exp (-s) : ℂ)

private def minus (a : ℝ → ℂ) (x : ℝ) : ℂ :=
  (exp (-x) : ℂ) * ∫ s in Iic x, a s * (exp s : ℂ)

variable {a : ℝ → ℂ} {M : ℝ} (ha : Continuous a) (hm : ∀ x, ‖a x‖ ≤ M)
include ha hm

private theorem top_int (x : ℝ) :
    IntegrableOn (fun s => a s * (exp (-s) : ℂ)) (Ioi x) :=
  (integrableOn_exp_neg_Ioi x).ofReal.bdd_mul ha.aestronglyMeasurable
    (ae_of_all _ hm)

private theorem bot_int (x : ℝ) :
    IntegrableOn (fun s => a s * (exp s : ℂ)) (Iic x) :=
  (integrableOn_exp_Iic x).ofReal.bdd_mul ha.aestronglyMeasurable
    (ae_of_all _ hm)

private theorem dplus (x : ℝ) : HasDerivAt (plus a) (plus a x - a x) x := by
  let f (s : ℝ) := a s * (exp (-s) : ℂ)
  have hc : Continuous f := by unfold f; fun_prop
  have he : (fun y => ∫ s in Ioi y, f s) = fun y =>
      (∫ s in Ioi (0 : ℝ), f s) - ∫ s in (0 : ℝ)..y, f s := by
    funext y
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (top_int ha hm 0) (top_int ha hm y)]
    abel
  have h : HasDerivAt (fun y => ∫ s in Ioi y, f s) (-f x) x := by
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_sub _
  have hn : (exp x : ℂ) * (exp (-x) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← exp_add]; simp
  convert (Real.hasDerivAt_exp x).ofReal_comp.fun_mul h using 1
  · rfl
  unfold plus f
  linear_combination a x * hn

private theorem dminus (x : ℝ) : HasDerivAt (minus a) (a x - minus a x) x := by
  let f (s : ℝ) := a s * (exp s : ℂ)
  have hc : Continuous f := by unfold f; fun_prop
  have he : (fun y => ∫ s in Iic y, f s) = fun y =>
      (∫ s in Iic (0 : ℝ), f s) + ∫ s in (0 : ℝ)..y, f s := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic (bot_int ha hm 0) (bot_int ha hm y)]
    abel
  have h : HasDerivAt (fun y => ∫ s in Iic y, f s) (f x) x := by
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  have hn : (exp x : ℂ) * (exp (-x) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← exp_add]; simp
  convert ((hasDerivAt_id' x).neg.exp).ofReal_comp.fun_mul h using 1
  · rfl
  simp only [minus, f, Pi.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
  linear_combination -a x * hn

private theorem split (x : ℝ) (K : ℝ → ℝ) (c : ℂ)
    (hl : ∀ t : ℝ, t < 0 → (K t : ℂ) = c * (exp t : ℂ) / 2)
    (hr : ∀ t : ℝ, 0 ≤ t → (K t : ℂ) = (exp (-t) : ℂ) / 2) :
    (∫ t, a (x+t) * (K t : ℂ)) = (plus a x + c * minus a x) / 2 := by
  let f (y : ℝ) := a y * (K (y-x) : ℂ)
  have he : (fun t => a (x+t) * (K t : ℂ)) = fun t => f (x+t) := by
    funext t
    simp [f]
  have hleft : EqOn f (fun y => (c * (exp (-x) : ℂ) / 2) * (a y * (exp y : ℂ))) (Iio x) := by
    intro y hy
    unfold f
    rw [hl _ (sub_neg.mpr hy), sub_eq_add_neg, exp_add, Complex.ofReal_mul]
    ring
  have hright : EqOn f (fun y => ((exp x : ℂ) / 2) * (a y * (exp (-y) : ℂ))) (Ici x) := by
    intro y hy
    unfold f
    rw [hr _ (sub_nonneg.mpr hy), neg_sub, sub_eq_add_neg, exp_add, Complex.ofReal_mul]
    ring
  have hi : IntegrableOn f (Iio x) :=
    IntegrableOn.congr_fun (((bot_int ha hm x).mono_set Iio_subset_Iic_self).const_mul _) hleft.symm measurableSet_Iio
  have hj : IntegrableOn f (Ici x) :=
    IntegrableOn.congr_fun (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi ((top_int ha hm x).const_mul _))
      hright.symm measurableSet_Ici
  rw [he, integral_add_left_eq_self f x, ← setIntegral_univ,
    ← Iio_union_Ici (a := x), setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici hi hj,
    setIntegral_congr_fun measurableSet_Iio hleft, setIntegral_congr_fun measurableSet_Ici hright,
    integral_const_mul, integral_const_mul, ← integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi]
  unfold plus minus
  ring

private theorem even_split : smooth a = fun x => (plus a x + minus a x) / 2 := by
  funext x
  rw [smooth, split ha hm x P 1, one_mul]
  · intro t ht; simp [P, abs_of_neg ht]
  · intro t ht; simp [P, abs_of_nonneg ht]

private theorem odd_split : odd a = fun x => (plus a x - minus a x) / 2 := by
  funext x
  rw [odd, split ha hm x W (-1), neg_one_mul, sub_eq_add_neg]
  · intro t ht; simp [W, abs_of_neg ht, not_le.mpr ht, neg_div]
  · intro t ht; simp [W, abs_of_nonneg ht, ht]

theorem smooth_deriv (x : ℝ) : HasDerivAt (smooth a) (odd a x) x := by
  rw [even_split ha hm, odd_split ha hm]
  convert ((dplus ha hm x).fun_add (dminus ha hm x)).div_const 2 using 1
  ring

theorem odd_deriv (x : ℝ) : HasDerivAt (odd a) (smooth a x - a x) x := by
  rw [even_split ha hm, odd_split ha hm]
  convert ((dplus ha hm x).fun_sub (dminus ha hm x)).div_const 2 using 1
  ring

theorem smooth_difference (x : ℝ) :
    smooth a x - smooth a 0 = x • ∫ r in Ioc (0 : ℝ) 1, odd a (x*r) := by
  have hc : Continuous (odd a) := continuous_iff_continuousAt.mpr fun t =>
    (odd_deriv ha hm t).continuousAt
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => smooth_deriv ha hm t)
    (hc.intervalIntegrable _ _)).symm

end Entangled.Green
