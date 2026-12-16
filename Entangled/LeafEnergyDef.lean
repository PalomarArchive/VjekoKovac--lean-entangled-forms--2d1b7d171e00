module

public import Entangled.Continuous
public import Entangled.ExponentialDef

@[expose] public section

/-! Wavelet averages and the auxiliary size of a selected leaf of an edge. -/

noncomputable section
namespace Entangled.Exponential

open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} [Fintype E]

/-- Wavelet in the first variable at a transversely shifted center. -/
def leafWave (G : Graph V E) (L : Forms V) (e : E) (g : Plane → ℂ)
    (v : V → ℝ) (u : ℝ × Plane) : ℂ :=
  ∫ s : ℝ, g (L (G.left e) u.2 + u.1 * (v (G.left e) + s),
    L (G.right e) u.2 + u.1 * v (G.right e)) * (W s : ℂ)

theorem leafWave_measurable (G : Graph V E) (L : Forms V) (e : E)
    (g : Plane → ℂ) (hm : Measurable g) :
    Measurable (Function.uncurry (leafWave G L e g)) := by
  have hl := (L (G.left e)).continuous_of_finiteDimensional.measurable
  have hr := (L (G.right e)).continuous_of_finiteDimensional.measurable
  have hn : StronglyMeasurable (fun w : ((V → ℝ) × (ℝ × Plane)) × ℝ =>
      g (L (G.left e) w.1.2.2 + w.1.2.1 * (w.1.1 (G.left e) + w.2),
        L (G.right e) w.1.2.2 + w.1.2.1 * w.1.1 (G.right e)) * (W w.2 : ℂ)) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact (hn.integral_prod_right' (ν := volume)).measurable

variable [DecidableEq V]

/-- Scale only the shift of the leaf and keep its neighboring shift fixed. -/
def leafShift (G : Graph V E) (e : E) (v : V → ℝ) (r : ℝ) : V → ℝ :=
  Function.update v (G.left e) (v (G.left e) * r)

theorem leafShift_measurable (G : Graph V E) (e : E) :
    Measurable (Function.uncurry (leafShift G e)) := by
  refine Measurable.of_eval fun i => ?_
  simp only [Function.uncurry, leafShift, Function.update_apply]
  by_cases h : i = G.left e <;> simp only [h, ↓reduceIte] <;> fun_prop

def leafSize (G : Graph V E) (L : Forms V) (e : E) (g : Plane → ℂ)
    (v : V → ℝ) (u : ℝ × Plane) : ℝ≥0∞ :=
  ‖leafWave G L e g v u‖ₑ +
    ∫⁻ r in Ioc (0 : ℝ) 1, ‖leafWave G L e g (leafShift G e v r) u‖ₑ

theorem leafSize_measurable (G : Graph V E) (L : Forms V) (e : E)
    (g : Plane → ℂ) (hm : Measurable g) :
    Measurable (Function.uncurry (leafSize G L e g)) := by
  have h := (leafWave_measurable G L e g hm).enorm
  have hh : Measurable (fun w : ((V → ℝ) × (ℝ × Plane)) × ℝ =>
      ‖leafWave G L e g (leafShift G e w.1.1 w.2) w.1.2‖ₑ) :=
    h.comp (((leafShift_measurable G e).comp
      (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
  exact h.add (hh.lintegral_prod_right' (ν := volume.restrict (Ioc 0 1)))

end Entangled.Exponential
