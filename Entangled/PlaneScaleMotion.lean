module

public import Entangled.PlaneScaleBound

/-!
# Weighted errors in scaled coordinates

Each of the three motion estimates of §4.3 gives an integral of a
supremum in the shift. The following lemma keeps exactly that order of
quantifiers. It permits a Gaussian weight multiplied by the envelope of
the velocities of all centre coordinates.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set
open scoped ENNReal

variable {V : Type} [Fintype V] {a β : ℝ}

theorem scaled_error_window (ha : 0 < a) (b : ℝ)
    (R : ℝ → (V → ℝ) → Plane → ℝ≥0∞) (d : (V → ℝ) → ℝ)
    (hd : Measurable d) (B : ℝ≥0∞) (C : ℝ)
    (hR : (∫⁻ t in Ioi (0:ℝ), (⨆ y : V → ℝ, ∫⁻ z, R t y z) *
      ENNReal.ofReal t⁻¹) ≤ B)
    (hC : (∫⁻ u, ENNReal.ofReal (d u)) ≤ ENNReal.ofReal C) :
    (∫⁻ t in Ioc a b, (∫⁻ x : Plane × (V → ℝ),
      R t (t • x.2) x.1 * ENNReal.ofReal (d x.2)) * ENNReal.ofReal t⁻¹) ≤ B * ENNReal.ofReal C := by
  refine le_trans ?_ (mul_le_mul_left hR _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioi_self.trans
    (Ioi_subset_Ioi ha.le)) le_rfl) fun t => ?_
  rw [mul_right_comm _ (ENNReal.ofReal t⁻¹) (ENNReal.ofReal C)]
  refine mul_le_mul_left (le_trans ?_ (mul_le_mul_right hC _)) _
  rw [Measure.volume_eq_prod, ← lintegral_prod_swap, ← lintegral_const_mul _ hd.ennreal_ofReal]
  refine (lintegral_prod_le _).trans (lintegral_mono fun u => ?_)
  dsimp only [Prod.swap_prod_mk]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left (le_iSup (fun y => ∫⁻ z, R t y z) (t • u)) _


theorem scaled_motion_window (ha : 0 < a) (b : ℝ) (hβ : 0 < β)
    (R : ℝ → (V → ℝ) → Plane → ℝ≥0∞) (B : ℝ≥0∞)
    (hR : (∫⁻ t in Ioi (0:ℝ), (⨆ y : V → ℝ, ∫⁻ z, R t y z) *
      ENNReal.ofReal t⁻¹) ≤ B) :
    (∫⁻ t in Ioc a b, (∫⁻ x : Plane × (V → ℝ),
      R t (t • x.2) x.1 * ENNReal.ofReal (shiftDensity β x.2)) * ENNReal.ofReal t⁻¹) ≤ B := by
  simpa only [ENNReal.ofReal_one, mul_one] using
    scaled_error_window ha b R (shiftDensity β) (shiftDensity_measurable β) B 1 hR
      (by rw [shiftDensity_lintegral hβ, ENNReal.ofReal_one])

theorem scaled_force_window (ha : 0 < a) (b : ℝ) (hβ : 0 < β)
    (R : ℝ → (V → ℝ) → Plane → ℝ≥0∞) (B : ℝ≥0∞)
    (hR : (∫⁻ t in Ioi (0:ℝ), (⨆ y : V → ℝ, ∫⁻ z, R t y z) *
      ENNReal.ofReal t⁻¹) ≤ B) :
    (∫⁻ t in Ioc a b, (∫⁻ x : Plane × (V → ℝ),
      R t (t • x.2) x.1 * ENNReal.ofReal (shiftForce x.2 * shiftDensity β x.2)) *
        ENNReal.ofReal t⁻¹) ≤ B * ENNReal.ofReal (shiftLoss V β) :=
  scaled_error_window ha b R (fun u => shiftForce u * shiftDensity β u)
    (shiftForce_measurable.mul (shiftDensity_measurable β)) B _ hR (shiftForce_lintegral hβ)

end Entangled.ContinuousGrid
