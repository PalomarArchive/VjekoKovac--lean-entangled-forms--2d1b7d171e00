module

public import Entangled.MoveResolventBound
public import Entangled.MoveFactor

/-!
# Resolvent estimates on a weight curve

The two distinguished endpoints are i and j, in either orientation.
The auxiliary column represents the product of ordinary columns.
At zero the mass factor is M 0. Away from zero its change cancels
the common factor in the two ordinary row densities.
-/

@[expose] public noncomputable section
namespace Entangled.Motion.Weights
open Spectral Spectral.MoveDual Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {V D K : Type} [Fintype D] [Fintype K] [DecidableEq D] [DecidableEq K]
    {ν : V → D → ℝ} {τ L N l B : ℝ} (W : Weights V D ν τ)

def inverseRatio (i : V) (t : ℝ) (x : D) := W.w 0 i x / W.w t i x
def directRatio (i : V) (t : ℝ) (x : D) := W.w t i x / W.w 0 i x
def logDot (i : V) (x : D) := W.dw i x / W.w 0 i x

omit [DecidableEq D] in
theorem inverseRatio_zero (i : V) : W.inverseRatio i 0 = 1 :=
  funext fun _ => div_self (W.wpos _ _).ne'

omit [DecidableEq D] in
theorem directRatio_zero (i : V) : W.directRatio i 0 = 1 :=
  funext fun _ => div_self (W.wpos _ _).ne'

omit [DecidableEq D] in
theorem inverseRatio_deriv (i : V) (x : D) :
    HasDerivAt (fun t => W.inverseRatio i t x) ((-W.logDot i) x) 0 := by
  have hw := W.wpos i x
  refine ((hasDerivAt_const (0:ℝ) (W.w 0 i x)).div (W.diffw i x) hw.ne').congr_deriv ?_
  simp only [Pi.neg_apply, logDot, zero_mul, zero_sub]
  field_simp

omit [DecidableEq D] in
theorem directRatio_deriv (i : V) (x : D) :
    HasDerivAt (fun t => W.directRatio i t x) (W.logDot i x) 0 :=
  (W.diffw i x).div_const _

omit [DecidableEq D] in
theorem logDot_le (i : V) (x : D) : |W.logDot i x| ≤ W.speed i x := by
  rw [logDot, abs_div, abs_of_pos (W.wpos _ _), speed]
  exact le_add_of_nonneg_left (div_nonneg (abs_nonneg _) W.pos.le)

variable (i j : V) (l : ℝ) (S : Matrix D D ℝ) (C : Matrix D K ℝ)

def resolventMeasure (z v : D → ℝ) (d : K → ℝ) (t u : ℝ) :=
  W.M 0 * measureValue l S C (W.inverseRatio i t) (W.directRatio j t) z v d u

theorem unit_near (ht : small l Sᵀ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (normal l S (W.inverseRatio i t) (W.directRatio j t)) := by
  have hu : IsUnit (normal l S (W.inverseRatio i 0) (W.directRatio j 0)) := by
    rw [W.inverseRatio_zero, W.directRatio_zero]
    exact unit_normal l S ht
  have hd := d_normal l S (W.inverseRatio_deriv i) (W.directRatio_deriv j)
  exact hd.continuousAt (Units.isOpen.mem_nhds hu)

theorem resolvent_deriv (h : small l S) (ht : small l Sᵀ) (z v : D → ℝ) (d : K → ℝ) :
    HasDerivAt (fun t => W.resolventMeasure i j l S C z v d t 0)
      (W.M 0 * velocity l S C (-W.logDot i) (W.logDot j)) 0 := by
  simp only [resolventMeasure, measure_zero]
  exact (value_deriv l S C h ht (W.inverseRatio_deriv i) (W.directRatio_deriv j)
    (W.inverseRatio_zero i) (W.directRatio_zero j)).const_mul _

theorem resolvent_mixed_deriv (h : small l S) (ht : small l Sᵀ) (z v : D → ℝ) (d : K → ℝ) :
    HasDerivAt (fun t => deriv (W.resolventMeasure i j l S C z v d t) 0)
      (W.M 0 * mixedVelocity l S C (-W.logDot i) (W.logDot j) z v d) 0 := by
  have hd := first_deriv l S C h ht (W.inverseRatio_deriv i) (W.directRatio_deriv j)
    (W.inverseRatio_zero i) (W.directRatio_zero j) z v d
  refine (hd.const_mul (W.M 0)).congr_of_eventuallyEq ?_
  filter_upwards [W.unit_near i j l S ht] with t hu
  exact ((first_spec l S C _ _ z v d hu).const_mul (W.M 0)).deriv

variable {i j l S C} (U : Slice ν i L) (T : Slice ν j L) (c : Axis K N W.e)
    (hB : 0 ≤ B) (hl : 0 ≤ l) (h : small l S) (ht : small l Sᵀ)
    (hp : MovePath l S C U.z T.z (W.radius U) (W.radius T) c.r B)
include hB hl h ht hp

/-- Weight motion, with the normalization M included. -/
theorem resolvent_bound :
    |deriv (fun t => W.resolventMeasure i j l S C U.z T.z c.z t 0) 0| ≤
      W.M 0 * (cost l B (2*L) (2*L) N * W.e) := by
  rw [(W.resolvent_deriv i j l S C h ht U.z T.z c.z).deriv, abs_mul, abs_of_pos W.pos]
  exact mul_le_mul_of_nonneg_left
    (velocity_bound (W.axis U) (W.axis T) c hB hl hp
      (fun x => by rw [Pi.neg_apply, abs_neg]; exact W.logDot_le i x) (W.logDot_le j)) W.pos.le

/-- Mixed motion with a measure insertion. No pointwise bound on
the logarithmic speeds is needed for this particular functional. -/
theorem resolvent_mixed_bound :
    |deriv (fun t => deriv (W.resolventMeasure i j l S C U.z T.z c.z t) 0) 0| ≤
      W.M 0 * (6 * cost l B (2*L) (2*L) N * W.e) := by
  rw [(W.resolvent_mixed_deriv i j l S C h ht U.z T.z c.z).deriv, abs_mul, abs_of_pos W.pos]
  exact mul_le_mul_of_nonneg_left
    (mixed_bound (W.axis U) (W.axis T) c hB hl hp
      (fun x => by rw [Pi.neg_apply, abs_neg]; exact W.logDot_le i x) (W.logDot_le j)) W.pos.le

end Entangled.Motion.Weights
