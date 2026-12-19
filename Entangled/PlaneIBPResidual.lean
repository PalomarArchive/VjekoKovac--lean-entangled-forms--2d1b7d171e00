module

public import Entangled.PlaneHeat

/-!
# Integrability from the nonnegative weight-error estimate

The residual is the positive part of the excess of |f| over an
integrable term g. We compare inner integrals and then outer integrals,
so the upper estimate needs no measurability of the error envelope.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Transport.Model
open MeasureTheory Set Finset
open scoped ENNReal

variable {V D : Type} [Fintype V] [DecidableEq V]
    (T : Model V D) {a b : ℝ} {C : ℝ≥0∞}

/-- An integrable remainder may have either sign. The null sets are
given in time-first order, as in the envelope regularity statement. -/
theorem integrable_of_error (ha : 0 < a) (hβ : 0 < T.β) (hC : C < ∞)
    (he : T.ErrorBound a b C) (f g : ScaledPoint V → ℝ)
    (hf : AEStronglyMeasurable f (scaledBase V a b)) (hg : Integrable g (scaledBase V a b))
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ᵐ x ∂volume,
      |f (t,x)| ≤ T.excess t x * shiftDensity T.β x.2 / t + g (t,x)) :
    Integrable f (scaledBase V a b) := by
  let R (p : ScaledPoint V) := max (|f p| - g p) 0
  have hr : Integrable R (scaledBase V a b) := by
    have hfa : AEMeasurable (fun p => |f p|) (scaledBase V a b) := by
      simpa only [Real.norm_eq_abs] using hf.norm.aemeasurable
    refine ⟨((hfa.sub hg.aemeasurable).max
      aemeasurable_const).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    refine lt_of_le_of_lt ?_ hC
    unfold scaledBase
    refine (lintegral_prod_le _).trans (le_trans ?_ he)
    refine lintegral_mono_ae ?_
    filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with t hs ht
    have ht' := ha.trans ht.1
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hs] with x hx
    rw [← ENNReal.ofReal_mul' (inv_nonneg.mpr ht'.le), ← div_eq_mul_inv,
      Real.norm_of_nonneg (show 0 ≤ R (t,x) from le_max_right _ _)]
    have hn : 0 ≤ T.excess t x :=
      add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => le_max_right _ _)
    exact ENNReal.ofReal_le_ofReal (max_le (sub_le_iff_le_add.mpr hx)
      (div_nonneg (mul_nonneg hn (shiftDensity_pos hβ _).le) ht'.le))
  refine Integrable.mono' (hr.add hg) hf (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  exact sub_le_iff_le_add.mp (le_max_left (|f p| - g p) 0)

end Entangled.ContinuousGrid.Transport.Model
