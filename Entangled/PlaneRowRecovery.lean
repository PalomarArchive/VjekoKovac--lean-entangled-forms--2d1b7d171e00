module

public import Entangled.PlaneRowBase
public import Entangled.MixedRecover

/-!
# Pointwise recovery after changing the row variance

For the normalized multiplier the switched square has an exact factor
of one half. Chebyshev interpolation therefore needs coefficient
cosh(√2)/2 in front of the weighted sum of resolvent row Hessians.
The remaining coefficient depends only on the Schur and mass bounds.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset Real Entangled.Resolvent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
    {μ ν d z : I → ℝ} {S S' : Matrix I J ℝ} {C C' : Matrix I K ℝ}
    {k δ L b A B : ℝ}

def tailCoeff (b A B : ℝ) : ℝ := (1 + 2 * A) * b * cosh (√2)^2 * B

omit [DecidableEq J] in
theorem RowSwitch.unit_energy (s : RowSwitch μ ν d z (√2)⁻¹)
    (hs : SameColumns μ ν S S') (hc : SameColumns μ ν C C') :
    energy (Sᵀ * diagonal d * C) = energy (S'ᵀ * diagonal z * C') / 2 := by
  rw [s.energy_eq hs hc, inv_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- Abstract row recovery with no power of k in either coefficient.
All operator, energy and Hessian hypotheses are at the new variance. -/
theorem RowSwitch.unit_recover (s : RowSwitch μ ν d z (√2)⁻¹)
    (hs : SameColumns μ ν S S') (hc : SameColumns μ ν C C')
    (hk : 2 ≤ k) (hd : 0 < δ) (hd' : δ ≤ 1) (hL : 0 < L) (hL' : L ≤ 1)
    (hb : 0 ≤ b) (ho : opSq S' b) (hot : opSq S'ᵀ b) (hlb : L * b ≤ 1/4)
    (hA : energy (k⁻¹ • S'ᵀ : Matrix J I ℝ) ≤ A) (hB : energy C' ≤ B)
    (Q : ℝ → ℝ)
    (hQ : ∀ l, 0 < l → l ≤ L →
      2 * energy (S'ᵀ * diagonal z * (res l S' * C')) ≤ Q l) :
    energy (Sᵀ * diagonal d * C) ≤
      cosh (√2) / 2 * (∑ j ∈ range (steps k + 1), |weight (steps k) L j| *
        Q (node (steps k) L j)) +
      tailCoeff b A B * rowHessian δ (k⁻¹ • S') (diagonal z) := by
  have hn := (steps_bounds hk).1
  have hq := recover_row_energy hk hd hL hL' hb ho hot hlb z C'
  rw [exceptional_row_cost] at hq
  have hp := cosh_pos (√2)
  have he : 0 ≤ rowHessian δ (k⁻¹ • S') (diagonal z) := gramHessian_nonneg hd _ _
  have ha := (energy_nonneg _).trans hA
  rw [s.unit_energy hs hc]
  refine (div_le_div_of_nonneg_right hq zero_le_two).trans ?_
  rw [add_div]
  refine add_le_add ?_ ?_
  · rw [show ∀ x : ℝ, 2 * cosh (√2) * x / 2 = cosh (√2) / 2 * (2 * x) by intro x; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hQ _ (node_pos hn hL j) (node_bounds hn hL j).2) (abs_nonneg _)
  · have hh := mul_le_mul (add_le_add hd' (mul_le_mul_of_nonneg_left hA zero_le_two))
      hB (energy_nonneg _) (by positivity)
    have h := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ b * cosh (√2)^2 * rowHessian δ (k⁻¹ • S') (diagonal z) by positivity)
    unfold tailCoeff
    linarith only [h]

end Entangled.Spectral
