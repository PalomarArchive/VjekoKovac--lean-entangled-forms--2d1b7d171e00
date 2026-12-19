module

public import Entangled.PlaneIBPTime
public import Entangled.PlaneIBPShift

/-!
# Integral balance on a finite window

The time observables include the fixed Gaussian density. Each first
variation A and its directional derivative G are given before weighting.
Their flux includes the derivative of the shift density and a factor
1/t. The full integral is with respect to the restricted product volume.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Finset

variable {V : Type} [Fintype V]

def flux (β : ℝ) (A G : V → ℝ → Plane × (V → ℝ) → ℝ) (i : V)
    (t : ℝ) (x : Plane × (V → ℝ)) :=
  (G i t x + x.2 i * A i t x) * shiftDensity β x.2 / t

variable [DecidableEq V]

/-- At each positive scale with the indicated regularity and
integrability, simultaneous translation integrates the flux to zero. -/
theorem integral_flux_zero {β t : ℝ} (hb : 0 < β) (ht : 0 < t)
    (A G : V → ℝ → Plane × (V → ℝ) → ℝ) (i : V) (w : Plane)
    (hflux : Integrable (flux β A G i t))
    (hlip : LocallyLipschitz (A i t))
    (hA : Integrable (fun x => A i t x * shiftDensity β x.2))
    (hd : ∀ᵐ x ∂volume, HasDerivAt
      (fun s : ℝ => A i t (x + s • (w, -β • Pi.single i 1))) (G i t x) 0) :
    (∫ x, flux β A G i t x) = 0 := by
  have hg : Integrable (fun x => (G i t x + x.2 i * A i t x) * shiftDensity β x.2) := by
    simpa only [flux, div_mul_cancel₀ _ ht.ne'] using hflux.mul_const t
  unfold flux
  rw [integral_div, integral_direction_shift hb w i hlip hA hg hd, zero_div]

/-- The spatial fluxes sum to zero. Subtracting the time derivative
gives exactly the initial boundary term minus the final one. -/
theorem integral_plane_balance (a b β : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : 0 < β)
    (F H : ℝ → Plane × (V → ℝ) → ℝ)
    (A G : V → ℝ → Plane × (V → ℝ) → ℝ) (w : ℝ → V → Plane)
    (hia : Integrable (F a)) (hib : Integrable (F b))
    (hH : Integrable (Function.uncurry H) ((volume.restrict (Ioc a b)).prod volume))
    (hac : ∀ᵐ x ∂volume, AbsolutelyContinuousOnInterval (fun t => F t x) a b)
    (hF : ContinuousOn (Function.uncurry F) {p : ℝ × (Plane × (V → ℝ)) | 0 < p.1})
    (hder : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂volume,
      HasDerivAt (fun s => F s x) (H t x) t)
    (hflux : ∀ i, Integrable (Function.uncurry (flux β A G i))
      ((volume.restrict (Ioc a b)).prod volume))
    (hspace : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc a b), LocallyLipschitz (A i t) ∧
      Integrable (fun x => A i t x * shiftDensity β x.2) ∧
      (∀ᵐ x ∂volume, HasDerivAt
        (fun s : ℝ => A i t (x + s • (w t i, -β • Pi.single i 1))) (G i t x) 0)) :
    (∫ p : ℝ × (Plane × (V → ℝ)), (∑ i, flux β A G i p.1 p.2) - H p.1 p.2
      ∂(volume.restrict (Ioc a b)).prod volume) = (∫ x, F a x) - ∫ x, F b x := by
  let R (i : V) (p : ℝ × (Plane × (V → ℝ))) := flux β A G i p.1 p.2
  let ν := (volume.restrict (Ioc a b)).prod (volume : Measure (Plane × (V → ℝ)))
  have hi (i : V) (_ : i ∈ Finset.univ) : Integrable (R i) ν := hflux i
  have hz (i : V) : (∫ p, R i p ∂ν) = 0 := by
    rw [integral_prod (R i) (hi i (Finset.mem_univ i))]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hspace i, ae_restrict_mem measurableSet_Ioc,
      (hflux i).prod_right_ae] with t hs ht hf
    exact integral_flux_zero hb (ha.trans ht.1) A G i (w t i) hf hs.1 hs.2.1 hs.2.2
  have hsum : (∫ p, ∑ i, R i p ∂ν) = 0 := by
    rw [integral_finsetSum _ hi]
    simp only [hz, sum_const_zero]
  have htime := integral_derivative_time_pos ha hab F H hia hib hH hac hF hder
  exact (integral_sub (integrable_finsetSum Finset.univ (f := R) hi) hH).trans <| by
    rw [hsum, show (∫ p, Function.uncurry H p ∂ν) = _ from htime, zero_sub, neg_sub]

end Entangled.ContinuousGrid
