module

public import Entangled.MoveStarGrid

/-!
# Trace-log motion and absorption of half the diagonal Hessian

This is Young's inequality in the form used immediately after the
mixed-motion estimate in the continuous argument. The factor k can
account for a linear combination of scaled centre directions.
-/

@[expose] public noncomputable section
namespace Entangled.Motion
open Spectral
open scoped ENNReal

variable {V D I J K : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {ν : V → D → ℝ} {τ δ H H' k : ℝ} (W : Weights V D ν τ)

/-- A block with a uniform bound, in the orientation for its insertion. -/
structure Test (I J : Type) [Fintype I] [Fintype J] (H : ℝ) where
  B : ℝ
  C : ℝ
  a : Axis I B W.e
  b : Axis J C W.e
  F : Block a b
  uniform : Within a b H

def logCost (H δ k : ℝ) :=
  ((1+k) * ((H^2 + 4*H) * (3+2*H^2) * H) +
    k^2 / 2 * (12 * H^2 * (3+2*H^2) * H)) * Real.log (2/δ)

private theorem young_root {k x Q : ℝ} (hx : 0 ≤ x) (hQ : 0 ≤ Q) :
    k * Real.sqrt (x * Q) ≤ Q/2 + k^2/2 * x := by
  rw [Real.sqrt_mul hx]
  nlinarith only [sq_nonneg (Real.sqrt Q - k * Real.sqrt x), Real.sq_sqrt hQ,
    congrArg (fun y => k ^ 2 * y) (Real.sq_sqrt hx)]

namespace Test
variable {W} (T : Test W I J H)

def flip : Test W J I H := ⟨T.C,T.B,T.b,T.a,T.F.flip,T.uniform.flip⟩

variable [DecidableEq I] [DecidableEq J]

def variation (δ : ℝ) (s y : ℝ) :=
  potential δ (weightedColumns (T.F.val s) (y • T.b.z))

def plainError (δ : ℝ) :=
  |deriv (fun s => W.M s * potential δ (T.F.val s)) 0|

def mixedError (δ : ℝ) :=
  |deriv (fun s => W.M s * deriv (T.variation δ s) 0) 0|

def Q (δ : ℝ) := deriv (deriv (T.variation δ 0)) 0

theorem Q_nonneg (hd : 0 < δ) : 0 ≤ T.Q δ := by
  unfold Q variation
  rw [(potential_measure_second hd (T.F.val 0) T.b.z).deriv]
  exact gramHessian_nonneg hd _ _

/-- Both derivatives exist, including at a repeated Gram eigenvalue. -/
theorem differentiable (hd : 0 < δ) :
    DifferentiableAt ℝ (fun s => W.M s * potential δ (T.F.val s)) 0 ∧
    DifferentiableAt ℝ (fun s => W.M s * deriv (T.variation δ s) 0) 0 := by
  refine ⟨(W.diffM.fun_mul (log_motion_deriv hd T.F.diff)).differentiableAt, ?_⟩
  have he (s : ℝ) : deriv (T.variation δ s) 0 =
      logPair δ (T.F.val s) (corr (T.F.val s) T.b.z) :=
    (potential_measure_first hd _ _).deriv
  simp_rw [he]
  exact (W.diffM.fun_mul (log_motion_mixed_deriv hd T.F.diff T.b.z)).differentiableAt

omit [DecidableEq J] in
theorem plain (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    T.plainError δ ≤
      (H^2 + 4*H) * (3+2*H^2) * Real.log (2/δ) * W.M 0 * (H * W.e) :=
  T.F.plain W hd hd' T.uniform.one T.uniform.left T.uniform.right

theorem mixed (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    T.mixedError δ ≤
      (H^2 + 4*H) * (3+2*H^2) * Real.log (2/δ) * W.M 0 * (H * W.e) +
      W.M 0 * Real.sqrt (12 * H ^ 2 * (3+2*H^2) *
        (Real.log (2/δ) * (H * W.e) * T.Q δ)) :=
  T.F.mixed W hd hd' T.uniform.one T.uniform.left T.uniform.right T.uniform.velocity

/-- This quantity is the part of the two error terms still to be
charged to the variation budget after absorption. -/
def error (δ k : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (T.plainError δ + k * T.mixedError δ - W.M 0 * T.Q δ / 2)

theorem absorb (hd : 0 < δ) (hd' : δ ≤ 1/2) (hk : 0 ≤ k) :
    T.plainError δ + k * T.mixedError δ ≤
      W.M 0 * T.Q δ / 2 + logCost H δ k * (W.M 0 * W.e) := by
  have hH := zero_le_one.trans T.uniform.one
  have hl := Real.log_nonneg ((one_le_div hd).mpr (show δ ≤ 2 by linarith))
  have he := W.e_nonneg
  let x := 12 * H ^ 2 * (3+2*H^2) * (Real.log (2/δ) * (H * W.e))
  have hx : 0 ≤ x := by unfold x; positivity
  have hu := mul_le_mul_of_nonneg_left (young_root (k := k) hx (T.Q_nonneg hd)) W.pos.le
  refine (add_le_add (T.plain hd hd') (mul_le_mul_of_nonneg_left (T.mixed hd hd') hk)).trans ?_
  rw [← mul_assoc (12 * H ^ 2 * (3+2*H^2))]
  unfold logCost
  unfold x at hu
  linarith only [hu]

theorem error_le (hd : 0 < δ) (hd' : δ ≤ 1/2) (hk : 0 ≤ k) :
    T.error δ k ≤ ENNReal.ofReal (logCost H δ k) * ENNReal.ofReal (W.M 0 * W.e) := by
  rw [← ENNReal.ofReal_mul' (mul_nonneg W.pos.le W.e_nonneg)]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr (T.absorb hd hd' hk))

end Test
end Entangled.Motion
