module

public import Entangled.PlaneScaleRare
public import Entangled.PlaneRowWindow

/-!
# The cost of the recovered distinguished square

The scaled edge contributes an interpolation remainder of order
(1 + β)². The other term uses the larger power (1 + β)⁴, uniform
over the interpolation nodes up to the factor 1/λ.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Real Finset Spectral

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {β l : ℝ}

def recoveryCoeff (G : Graph V E) (L : Forms V) (l : ℝ) :=
  54 * cosh (√2)^2 * rareRowCoeff G L / l + exceptionalCoeff G * (26 * logCoeff G L)

theorem recoveryCoeff_nonneg (G : Graph V E) (L : Forms V) (hl : 0 < l) :
    0 ≤ recoveryCoeff G L l := by
  have hn := rareRowCoeff_nonneg G L
  have he := logCoeff_nonneg G L
  have hc := starCoeff_pos G
  unfold recoveryCoeff exceptionalCoeff tailCoeff
  positivity

variable [Nonempty E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)

include hτ hm in
theorem recovery_coeff_bound (hβ : 0 < β) (l : ℝ) :
    (54 * cosh (√2)^2 * (rareRowCoeff G L * (1+β)^4 * areas n m S D.e) / l +
      exceptionalCoeff G * (26 * logCoeff G L * (1+β)^2 * areas n m S D.e)) * D.H^5 ≤
      recoveryCoeff G L l * (1+β)^4 * restrictedCost 5 (areas n m S) := by
  have hh := D.H_ge_one S hτ
  have hc : 0 ≤ exceptionalCoeff G := by
    have := starCoeff_pos G
    unfold exceptionalCoeff tailCoeff
    positivity
  have he := logCoeff_nonneg G L
  have hn : 0 ≤ areas n m S D.e := by unfold areas; positivity
  have h₅ : restrictedCost 5 (areas n m S) = areas n m S D.e * D.H^5 := by
    simpa only [Nat.cast_ofNat] using D.cost_eq S hτ hm 5
  have hs : (1+β)^2 ≤ (1+β)^4 := pow_le_pow_right₀ (le_add_of_nonneg_right hβ.le) (by norm_num)
  rw [h₅]
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hn) hc))
    (by positivity)).trans_eq ?_
  unfold recoveryCoeff
  ring

end Entangled.ContinuousGrid.WindowData
