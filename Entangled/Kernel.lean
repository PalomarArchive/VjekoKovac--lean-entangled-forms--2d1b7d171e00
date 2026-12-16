module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# An integrable envelope for the continuous form

For each center and scale, only the zeroth and the order `N+1` decay
seminorms are needed for this majorant. The proof uses mathlib's
`finite_integral_one_add_norm` and Schwartz seminorm inequalities.
-/

noncomputable section

namespace Entangled

open MeasureTheory
open scoped ENNReal SchwartzMap

/-- An integrable radial majorant, independent of the kernel family. -/
def envelope {V : Type} [Fintype V] (v : V → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (Fintype.card V + 1)) *
    ENNReal.ofReal ((1 + ‖v‖) ^ (-((Fintype.card V + 1 : ℕ) : ℝ)))

theorem measurable_envelope (V : Type) [Fintype V] : Measurable (@envelope V _) := by
  unfold envelope
  fun_prop

theorem envelope_finite (V : Type) [Fintype V] : (∫⁻ v : V → ℝ, envelope v) < ∞ := by
  have hd : (Module.finrank ℝ (V → ℝ) : ℝ) < ((Fintype.card V + 1 : ℕ) : ℝ) := by
    simp
  unfold envelope
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finite_integral_one_add_norm hd)

/-- Two decay seminorms suffice at each point, including `v = 0`. -/
theorem envelope_bound {V : Type} [Fintype V] (f : 𝓢(V → ℝ, ℂ)) (B : ℝ)
    (h0 : SchwartzMap.seminorm ℝ 0 0 f ≤ B)
    (hN : SchwartzMap.seminorm ℝ (Fintype.card V + 1) 0 f ≤ B) (v : V → ℝ) :
    ‖f v‖ₑ ≤ ENNReal.ofReal B * envelope v := by
  let k := Fintype.card V + 1
  have hl := (SchwartzMap.norm_le_seminorm ℝ f v).trans h0
  have hh := (SchwartzMap.norm_pow_mul_le_seminorm ℝ f k v).trans hN
  have hB := (norm_nonneg _).trans hl
  have h : ‖f v‖ * (1 + ‖v‖) ^ k ≤ B * (2 : ℝ) ^ k := by
    rcases le_total ‖v‖ 1 with hv | hv
    · exact mul_le_mul hl (pow_le_pow_left₀ (by positivity) (by linarith) k)
        (by positivity) hB
    calc
      _ ≤ ‖f v‖ * (2 * ‖v‖) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) (norm_nonneg _)
      _ = (‖v‖ ^ k * ‖f v‖) * (2 : ℝ) ^ k := by rw [mul_pow]; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  rw [← ofReal_norm, envelope, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← mul_assoc, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr h

end Entangled
