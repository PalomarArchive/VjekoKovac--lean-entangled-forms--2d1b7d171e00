module

public import Entangled.Common
public import Entangled.PlaneDensity
public import Entangled.PlaneIBP

/-!
# Directional integration by parts for the independent shift

With y = t • u, the Gaussian shift has variance β in the u coordinates.
The field (t • vᵢ, -β • eᵢ) differentiates its density to uᵢ times
the same density. Integration in the full plane and shift space then
removes the shift multiplier in the moving-weights heat equation.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Finset

variable {V : Type} [Fintype V] {β : ℝ}

theorem shiftDensity_smooth (β : ℝ) :
    ContDiff ℝ 1 (shiftDensity β : (V → ℝ) → ℝ) := by
  classical
  unfold shiftDensity
  induction (univ : Finset V) using Finset.induction_on with
  | empty => simp only [prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    refine ContDiff.mul ?_ ih
    unfold Heat.g
    fun_prop

theorem shiftDensity_locallyLipschitz (β : ℝ) :
    LocallyLipschitz (shiftDensity β : (V → ℝ) → ℝ) :=
  (shiftDensity_smooth β).locallyLipschitz

variable [DecidableEq V]

/-- The factor β in the velocity cancels the inverse variance. -/
theorem shiftDensity_direction (hβ : 0 < β) (u : V → ℝ) (i : V) :
    HasDerivAt (fun s : ℝ => shiftDensity β (u + s • (-β • Pi.single i 1)))
      (u i * shiftDensity β u) 0 := by
  have he (s : ℝ) : u + s • (-β • Pi.single i 1) =
      Function.update u i (u i + s * (-β)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj, Function.update_of_ne]
  have hs : HasDerivAt (fun s : ℝ => u i + s * (-β)) (-β) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (-β)).const_add (u i))
  have hg := (Heat.g_spatial hβ (u i + 0 * (-β))).comp (0:ℝ) hs
  have hf (s : ℝ) : shiftDensity β (u + s • (-β • Pi.single i 1)) =
      (∏ j ∈ univ.erase i, Heat.g β (u j)) * Heat.g β (u i + s * (-β)) := by
    rw [he, shiftDensity_eq]
    simpa using congrFun (Heat.density_slice β 1 u i) (u i + s * (-β))
  simp_rw [hf]
  refine (hg.const_mul _).congr_deriv ?_
  unfold shiftDensity
  rw [← prod_erase_mul _ (fun j => Heat.g β (u j)) (mem_univ i), zero_mul, add_zero]
  field_simp

/-- Gaussian integration by parts, with an arbitrary simultaneous
translation in the plane. The derivative is assumed only a.e. -/
theorem integral_direction_shift (hβ : 0 < β) (w : Plane) (i : V)
    {F G : Plane × (V → ℝ) → ℝ} (hlip : LocallyLipschitz F)
    (hf : Integrable (fun x => F x * shiftDensity β x.2))
    (hg : Integrable (fun x => (G x + x.2 i * F x) * shiftDensity β x.2))
    (hder : ∀ᵐ x ∂volume,
      HasDerivAt (fun s : ℝ => F (x + s • (w, -β • Pi.single i 1))) (G x) 0) :
    (∫ x, (G x + x.2 i * F x) * shiftDensity β x.2) = 0 := by
  have hc : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) := by fun_prop
  have hd : ContDiff ℝ 1 (fun x : Plane × (V → ℝ) => shiftDensity β x.2) :=
    (shiftDensity_smooth β).comp contDiff_snd
  have : (volume : Measure (Plane × (V → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    infer_instance
  refine integral_direction_zero (w, -β • Pi.single i 1)
    (hc.locallyLipschitz.comp (hlip.prodMk hd.locallyLipschitz)) hf hg ?_
  filter_upwards [hder] with x hx
  refine (hx.fun_mul (shiftDensity_direction hβ x.2 i)).congr_deriv ?_
  simp only [zero_smul, add_zero]
  ring

end Entangled.ContinuousGrid
