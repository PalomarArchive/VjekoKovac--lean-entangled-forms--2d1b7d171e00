module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration of an almost everywhere directional derivative

In §6.2 the weights are only locally Lipschitz. Integrating a finite
translation increment in two orders gives the required integration by
parts without differentiating the weights a second time. The skew
translation also transports the exceptional set in the a.e. hypothesis.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- At every base point, the translated path on a compact segment
is absolutely continuous. -/
theorem absCont_translate {F : X → ℝ} (hlip : LocallyLipschitz F)
    (x v : X) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun s : ℝ => F (x + s • v)) a b := by
  have hc : ContDiff ℝ 1 (fun s : ℝ => x + s • v) := by fun_prop
  obtain ⟨_, h⟩ := (hlip.comp hc.locallyLipschitz).locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (isCompact_uIcc (a := a) (b := b))
  exact h.absolutelyContinuousOnInterval

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [SigmaFinite μ] [Measure.IsAddRightInvariant μ]

theorem translate_measure (v : X) (ν : Measure ℝ) [SFinite ν] :
    MeasurePreserving (fun z : ℝ × X => (z.1, z.2 + z.1 • v))
      (ν.prod μ) (ν.prod μ) :=
  MeasurePreserving.skew_product (g := fun s x => x + s • v) (MeasurePreserving.id ν)
    (by unfold Function.uncurry; fun_prop)
    (Filter.Eventually.of_forall fun s => (measurePreserving_add_right μ (s • v)).map_eq)

/-- Pull the good points of a derivative back to almost every line.
Fubini is applied only after a measure-preserving change of variables. -/
theorem ae_translate (v : X) (ν : Measure ℝ) [SFinite ν]
    {P : X → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, ∀ᵐ s ∂ν, P (x + s • v) := by
  have he : ∀ᵐ z ∂ν.prod μ, P z.2 := Measure.quasiMeasurePreserving_snd.ae hp
  have h := (translate_measure (μ := μ) v ν).quasiMeasurePreserving.ae he
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

theorem integral_direction_zero {F G : X → ℝ} (v : X)
    (hlip : LocallyLipschitz F) (hf : Integrable F μ) (hg : Integrable G μ)
    (hder : ∀ᵐ x ∂μ, HasDerivAt (fun s : ℝ => F (x + s • v)) (G x) 0) :
    (∫ x, G x ∂μ) = 0 := by
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  have he : ∀ᵐ x ∂μ, (∫ s, G (x + s • v) ∂ν) = F (x + v) - F x := by
    filter_upwards [ae_translate v ν hder] with x hx
    have hc := (absCont_translate hlip x v 0 1).integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le zero_le_one, one_smul, zero_smul, add_zero] at hc
    refine (integral_congr_ae ?_).trans hc
    filter_upwards [hx] with s hs
    have hd : HasDerivAt (fun t : ℝ => F (x + t • v)) (G (x + s • v)) s := by
      simpa only [hasDerivAt_iff_tendsto_slope_zero, zero_add, zero_smul, add_zero,
        add_smul, add_assoc] using hs
    exact hd.deriv.symm
  have hi : Integrable (fun z : ℝ × X => G (z.2 + z.1 • v)) (ν.prod μ) :=
    (translate_measure v ν).integrable_comp_of_integrable (hg.comp_snd ν)
  calc
    _ = ∫ s, ∫ x, G (x + s • v) ∂μ ∂ν := by
      simp only [integral_add_right_eq_self]
      simp [ν]
    _ = ∫ x, ∫ s, G (x + s • v) ∂ν ∂μ := by
      rw [← integral_prod _ hi, integral_prod_symm _ hi]
    _ = ∫ x, F (x + v) - F x ∂μ := integral_congr_ae he
    _ = 0 := by rw [integral_sub (hf.comp_add_right v) hf, integral_add_right_eq_self, sub_self]

end Entangled.ContinuousGrid
