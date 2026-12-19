module

public import Entangled.PlaneScaleResidual
public import Entangled.MoveScalarWindow

/-!
# The cost of the transport errors on a finite window

The time direction introduces the Gaussian first moments. The spatial
directions do not. Keeping their coefficients separate avoids an extra
factor of the shift size on the spatial errors.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} [Fintype V] {a β A C : ℝ}

theorem shiftLoss_lintegral (hβ : 0 < β) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    (∫⁻ u : V → ℝ, ENNReal.ofReal ((A * shiftForce u + C) * shiftDensity β u)) ≤
      ENNReal.ofReal (A * shiftLoss V β + C) := by
  have hn (u : V → ℝ) : 0 ≤ shiftForce u * shiftDensity β u :=
    mul_nonneg (shiftForce_nonneg u) (shiftDensity_pos hβ u).le
  obtain ⟨hi,hb⟩ := shiftForce_integral (V := V) hβ
  have hj := (shiftDensity_integrable (V := V) hβ).const_mul C
  simp only [add_mul, mul_assoc]
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun u => A * (shiftForce u * shiftDensity β u)
      + C * shiftDensity β u) ((hi.const_mul A).add hj)
    (ae_of_all _ fun u => add_nonneg (mul_nonneg hA (hn u))
      (mul_nonneg hC (shiftDensity_pos hβ u).le)),
    integral_add (hi.const_mul A) hj, integral_const_mul, integral_const_mul,
    shiftDensity_mass hβ, mul_one]
  exact ENNReal.ofReal_le_ofReal (add_le_add_left (mul_le_mul_of_nonneg_left hb hA) _)

/-- A force on the rescaled window dominated by a majorant whose
plane integral is bounded uniformly in the original shift. -/
theorem scaled_cost_of_majorant (ha : 0 < a) (b : ℝ) (hβ : 0 < β)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (F : ℝ → Plane × (V → ℝ) → ℝ) (R : ℝ → (V → ℝ) → Plane → ℝ≥0∞)
    (hF : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ u : V → ℝ, ∀ᵐ z ∂volume,
      ENNReal.ofReal (F t (z,u)) ≤ ENNReal.ofReal (A * shiftForce u + C) *
        (ENNReal.ofReal t * R t (t • u) z)) :
    (∫⁻ t in Ioc a b, (∫⁻ x, ENNReal.ofReal (F t x * shiftDensity β x.2)) *
      ENNReal.ofReal t⁻¹) ≤
    (∫⁻ t in Ioi (0:ℝ), ⨆ y : V → ℝ, ∫⁻ z, R t y z) * ENNReal.ofReal (A * shiftLoss V β + C) := by
  let d (u : V → ℝ) := (A * shiftForce u + C) * shiftDensity β u
  have hd : Measurable d :=
    ((measurable_const.mul shiftForce_measurable).add measurable_const).mul
      (shiftDensity_measurable β)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set (show Ioc a b ⊆ Ioi 0 from fun _ hx => ha.trans hx.1))
  refine lintegral_mono_ae ?_
  filter_upwards [hF, ae_restrict_mem measurableSet_Ioc] with t hx ht
  have ht' := ha.trans ht.1
  refine le_trans ?_ (mul_le_mul_right (shiftLoss_lintegral (V := V) hβ hA hC) _)
  rw [Measure.volume_eq_prod, ← lintegral_prod_swap]
  refine (mul_le_mul_left (lintegral_prod_le _) _).trans ?_
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul _ hd.ennreal_ofReal]
  refine lintegral_mono fun u => ?_
  refine le_trans ?_ (mul_le_mul_left (le_iSup (fun y => ∫⁻ z, R t y z) (t • u)) _)
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hx u] with z hz
  dsimp only [Prod.swap_prod_mk, d]
  rw [ENNReal.ofReal_mul' (shiftDensity_pos hβ u).le,
    ENNReal.ofReal_mul' (shiftDensity_pos hβ u).le]
  refine (mul_le_mul_left (mul_le_mul_left hz _) _).trans_eq ?_
  have hp : ENNReal.ofReal t * ENNReal.ofReal t⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul ht'.le, mul_inv_cancel₀ ht'.ne', ENNReal.ofReal_one]
  conv_rhs => rw [← mul_one (R t (t • u) z), ← hp]
  ac_rfl

namespace WindowData

variable [Fintype E] [Nonempty E] {G : Graph V E} {L : Forms V}
    {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L)

include hτ hm hn hS hL

theorem scaled_cost (ha : 0 < a) (b : ℝ) (hβ : 0 < β) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (F : ℝ → Plane × (V → ℝ) → ℝ)
    (hF : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ u : V → ℝ, ∀ᵐ z ∂volume,
      let p := center L z + t • u
      ENNReal.ofReal (F t (z,u)) ≤ ENNReal.ofReal (A * shiftForce u + C) *
        (ENNReal.ofReal t * coneMotion n D.τ (shiftEnvelope D.U D.e) t
          (p (G.left D.e),p (G.right D.e)))) :
    (∫⁻ t in Ioc a b, (∫⁻ x, ENNReal.ofReal (F t x * shiftDensity β x.2)) *
      ENNReal.ofReal t⁻¹) ≤ (8 * (allEdgeBudget G L *
        ENNReal.ofReal (restrictedCost 2 (areas n m S)))) * ENNReal.ofReal (A * shiftLoss V β + C) := by
  let R (t : ℝ) (y : V → ℝ) (z : Plane) := coneMotion n D.τ (shiftEnvelope D.U D.e) t
    (L (G.left D.e) z + y (G.left D.e), L (G.right D.e) z + y (G.right D.e))
  refine (scaled_cost_of_majorant ha b hβ hA hC F R hF).trans (mul_le_mul_left ?_ _)
  exact (shiftMotion_global G L hL D.e n hn S D.U D.unit hS D.cutoff).trans
    (D.motion_cost_le S hτ hm)

end WindowData
end Entangled.ContinuousGrid
