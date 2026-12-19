module

public import Entangled.PlaneScaleCost
public import Entangled.PlaneScaleWindow

/-!
# Absolute integrability from the §4.3 motion budget

The Gaussian average of a locally integrable force is controlled in
the actual product measure. The only required regularity of the force
is almost-everywhere strong measurability of its weighted version.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} [Fintype V] {a b β A C : ℝ}

theorem scaled_cost_finite (ha : 0 < a) (hβ : 0 < β) (F : ℝ → Plane × (V → ℝ) → ℝ)
    (hf : AEStronglyMeasurable (fun x : ScaledPoint V =>
      F x.1 x.2 * shiftDensity β x.2.2 / x.1) (scaledBase V a b))
    (hB : (∫⁻ t in Ioc a b, (∫⁻ x, ENNReal.ofReal (|F t x| * shiftDensity β x.2)) *
      ENNReal.ofReal t⁻¹) < ∞) :
    Integrable (fun x : ScaledPoint V => F x.1 x.2 * shiftDensity β x.2.2 / x.1)
      (scaledBase V a b) := by
  refine ⟨hf, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  rw [scaledBase]
  refine (lintegral_prod_le _).trans_lt (lt_of_le_of_lt ?_ hB)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := ha.trans ht.1
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  dsimp only
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht', abs_mul, abs_of_pos (shiftDensity_pos hβ _),
    div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.mpr ht'.le)]

namespace WindowData

variable [Fintype E] [Nonempty E] {G : Graph V E} {L : Forms V}
    {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L)

include hτ hm hn hS hL

theorem scaled_cost_integrable (ha : 0 < a) (b : ℝ) (hβ : 0 < β) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (F : ℝ → Plane × (V → ℝ) → ℝ)
    (hf : AEStronglyMeasurable (fun x : ScaledPoint V =>
      F x.1 x.2 * shiftDensity β x.2.2 / x.1) (scaledBase V a b))
    (hF : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ u : V → ℝ, ∀ᵐ z ∂volume,
      let p := center L z + t • u
      ENNReal.ofReal |F t (z,u)| ≤ ENNReal.ofReal (A * shiftForce u + C) *
        (ENNReal.ofReal t * coneMotion n D.τ (shiftEnvelope D.U D.e) t
          (p (G.left D.e),p (G.right D.e)))) :
    Integrable (fun x : ScaledPoint V => F x.1 x.2 * shiftDensity β x.2.2 / x.1)
      (scaledBase V a b) := by
  refine scaled_cost_finite ha hβ F hf ?_
  refine (D.scaled_cost S hτ hm hn hS hL ha b hβ hA hC (fun t x => |F t x|) hF).trans_lt ?_
  have he := allEdgeBudget_finite G L
  finiteness

end WindowData
end Entangled.ContinuousGrid
