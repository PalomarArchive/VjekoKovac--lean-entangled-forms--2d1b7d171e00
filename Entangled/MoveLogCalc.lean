module

public import Entangled.MoveLogBounds
public import Entangled.MoveTrace

/-!
# Weight derivatives of the logarithmic functional in §4.3

The Gram matrix, its logarithm, the potential, and the directional
pairing are all differentiated on the given path. Weight changes may
affect both factors of the Gram matrix. The direction is held fixed.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset Filter
open scoped Topology

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {F : ℝ → Matrix I J ℝ} {N : Matrix I J ℝ} {x δ : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem gramMove_deriv (hf : ∀ i j, HasDerivAt (fun t => F t i j) (N i j) x) (i j : I) :
    HasDerivAt (fun t => (F t * (F t)ᵀ) i j) (gramMove (F x) N i j) x := by
  rw [gramMove, add_comm]
  simp only [Matrix.mul_apply, transpose_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun a _ => (hf i a).fun_mul (hf j a)

omit [Fintype I] [DecidableEq I] in
theorem corrMove_deriv [DecidableEq J] (hf : ∀ i j, HasDerivAt (fun t => F t i j) (N i j) x)
    (z : J → ℝ) (i j : I) :
    HasDerivAt (fun t => corr (F t) z i j) (corrMove (F x) N z i j) x := by
  rw [corrMove, add_comm]
  simp only [corr_entry, Matrix.add_apply, Matrix.mul_apply (M := _ * diagonal _),
    mul_diagonal, transpose_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun a _ => ((hf i a).mul_const (z a)).fun_mul (hf j a)

theorem log_motion_deriv (hd : 0 < δ)
    (hf : ∀ i j, HasDerivAt (fun t => F t i j) (N i j) x) :
    HasDerivAt (fun t => potential δ (F t))
      (logPair δ (F x) (gramMove (F x) N)) x :=
  potential_hasDerivAt hd (gramMove_deriv hf)

theorem log_motion_mixed_deriv [DecidableEq J] (hd : 0 < δ)
    (hf : ∀ i j, HasDerivAt (fun t => F t i j) (N i j) x) (z : J → ℝ) :
    HasDerivAt (fun t => logPair δ (F t) (corr (F t) z))
      (polarization δ (F x) (gramMove (F x) N) (corr (F x) z) +
        logPair δ (F x) (corrMove (F x) N z)) x :=
  logPair_hasDerivAt (V := fun t => corr (F t) z) hd
    (gramMove_deriv hf) (corrMove_deriv hf z)

namespace LogControl

variable {r u : I → ℝ} {s v z : J → ℝ} {B e : ℝ} {m : ℝ → ℝ} {dm : ℝ}

/-- Weight derivative of the rescaled functional, with no bound on
the pointwise logarithmic speed required. -/
theorem plain_motion (h : LogControl (F x) N r s u v z B e)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hm : 0 ≤ m x)
    (hm' : HasDerivAt m dm x) (hdm : |dm| ≤ m x * e)
    (hf : ∀ i j, HasDerivAt (fun t => F t i j) (N i j) x) :
    |deriv (fun t => m t * potential δ (F t)) x| ≤
      (B^2 + 4*B) * (3+2*B^2) * Real.log (2/δ) * m x * e := by
  rw [(hm'.fun_mul (log_motion_deriv hd hf)).deriv]
  exact h.plain_coeff hd hd' hm hdm

/-- Weight derivative of the rescaled first variation. Set z to zero
on every block missing the varied coordinate. -/
theorem mixed_motion [DecidableEq J] (h : LogControl (F x) N r s u v z B e)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hm : 0 ≤ m x)
    (hm' : HasDerivAt m dm x) (hdm : |dm| ≤ m x * e)
    (hf : ∀ i j, HasDerivAt (fun t => F t i j) (N i j) x)
    (hvel : ∀ i j, u i + v j ≤ B) :
    |deriv (fun t => m t * logPair δ (F t) (corr (F t) z)) x| ≤
      (B^2 + 4*B) * (3+2*B^2) * Real.log (2/δ) * m x * e +
      m x * Real.sqrt (12 * B ^ 2 * (3+2*B^2) *
        (Real.log (2/δ) * e * gramHessian δ (F x) (corr (F x) z))) := by
  rw [(hm'.fun_mul (log_motion_mixed_deriv hd hf z)).deriv]
  exact h.mixed_coeff hd hd' hm hdm hvel

end LogControl
end Entangled.Spectral
