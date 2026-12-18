module

public import Entangled.RealWindows
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The positive measure for graph summation in §2.2

The order of coordinates is scale, shift, center. The normalizer may depend
on all three. No measurability of the singular vectors in §3 is needed.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Transfer
open scoped ENNReal

abbrev Parameter (V : Type) := ℝ × (V → ℝ) × Plane

variable {V E : Type} [Fintype V]

/-- The window restriction ensures the original positive scale is used.
The extension at nonpositive arguments lets us construct local data on
the ambient product of Euclidean spaces. -/
def positiveScale (t : ℝ) : ℝ := if 0 < t then t else 1

theorem positiveScale_pos (t : ℝ) : 0 < positiveScale t := by
  by_cases h : 0 < t <;> simp [positiveScale, h]

theorem positiveScale_measurable : Measurable positiveScale :=
  Measurable.ite measurableSet_Ioi measurable_id measurable_const

def windowBase (V : Type) [Fintype V] (a b : ℝ) : Measure (Parameter V) :=
  (volume.restrict (Ioc a b)).prod (volume.prod volume)

def windowDensity (β : ℝ) (u : Parameter V) : ℝ≥0∞ :=
  ENNReal.ofReal u.1⁻¹ * ENNReal.ofReal (Heat.density β u.1 u.2.1)

theorem measurable_windowDensity (β : ℝ) :
    Measurable (windowDensity (V := V) β) := by
  unfold windowDensity Heat.density Heat.g
  fun_prop

def windowMeasure (a b β : ℝ) (w : Parameter V → ℝ) : Measure (Parameter V) :=
  (windowBase V a b).withDensity (fun u => windowDensity β u * ENNReal.ofReal (w u))

theorem window_lintegral (a b β : ℝ) (f : Parameter V → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t in Ioc a b, shifted (fun t y => ∫⁻ z, f (t,y,z)) β t * ENNReal.ofReal t⁻¹) =
      ∫⁻ u, windowDensity β u * f u ∂windowBase V a b := by
  have hm : Measurable (fun u => windowDensity β u * f u) := (measurable_windowDensity (V := V) β).mul hf
  unfold windowBase
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun t => ?_
  have hm₁ : Measurable (fun yz : (V → ℝ) × Plane => windowDensity β (t, yz) * f (t, yz)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hm₁.aemeasurable]
  unfold shifted
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  dsimp only [windowDensity]
  ac_rfl

/-- Absorb the normalizer into the outer measure once. -/
theorem window_lintegral_reweight {a : ℝ} (ha : 0 < a) (b β : ℝ)
    (f : Parameter V → ℝ≥0∞) (hf : Measurable f) (w : Parameter V → ℝ) (hw : Measurable w)
    (g : Parameter V → ℝ≥0∞)
    (he : ∀ u, 0 < u.1 → f u = ENNReal.ofReal (w u) * g u) :
    (∫⁻ t in Ioc a b, shifted (fun t y => ∫⁻ z, f (t,y,z)) β t * ENNReal.ofReal t⁻¹) =
      ∫⁻ u, g u ∂windowMeasure a b β w := by
  rw [window_lintegral _ _ _ _ hf, windowMeasure,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (f := fun u => windowDensity β u * ENNReal.ofReal (w u))
      ((measurable_windowDensity β).mul hw.ennreal_ofReal)
      (by filter_upwards with u; dsimp [windowDensity]; finiteness)]
  have ht : ∀ᵐ u ∂windowBase V a b, 0 < u.1 := by
    unfold windowBase
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < t from
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ha.trans ht.1)
  refine lintegral_congr_ae (ht.mono ?_)
  intro u hu
  dsimp only [Pi.mul_apply]
  rw [he u hu, mul_assoc]

variable [Fintype E] [DecidableEq V]

private theorem total_measurable {D X : Type} [Fintype D] [MeasurableSpace X]
    (G : Graph V E) (u v : V → D → X → ℝ) (F : E → D × D → ℂ)
    (hu : ∀ i j, Measurable (u i j)) (hv : ∀ i j, Measurable (v i j)) :
    Measurable (fun x => Atom.total G (fun i j => u i j x) (fun i j => (v i j x : ℂ)) F) := by
  simp only [Atom.total]
  refine Finset.measurable_fun_sum _ fun z _ => Measurable.fun_mul ?_ measurable_const
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  exact (Complex.measurable_ofReal.comp (hu i (z i))).fun_mul
    (Complex.measurable_ofReal.comp (hv i (z i)))

theorem unitShiftTable_measurable (n m : ℕ) (G : Graph V E) (P : Set V) (L : Forms V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) :
    Measurable (fun u : Parameter V => unitShiftTable n m G P L U u.1 u.2.1 u.2.2) := by
  have hp (i : V) : Measurable (fun u : Parameter V => (u.1, L i u.2.2 + u.2.1 i)) :=
    measurable_fst.prodMk (((L i).continuous_of_finiteDimensional.measurable.comp
      measurable_snd.snd).fun_add ((measurable_pi_apply i).comp measurable_snd.fst))
  have hg (i : V) (x : Fin (m+2)) :
      Measurable (fun u : Parameter V => shiftMass n m u.1 (L i u.2.2 + u.2.1 i) x) :=
    by simpa only [Function.comp_def] using (shiftMass_measurable n m x).comp (hp i)
  have ho (i : V) (x : Fin (m+2)) :
      Measurable (fun u : Parameter V => unitShiftMask n m P u.1 (L i u.2.2 + u.2.1 i) i x) :=
    by simpa only [Function.comp_def] using (unitShiftMask_measurable n m P i x).comp (hp i)
  have h := total_measurable (X := Parameter V) (D := Fin (m+2)) G
    (fun i a u => shiftMass n m u.1 (L i u.2.2 + u.2.1 i) a)
    (fun i a u => unitShiftMask n m P u.1 (L i u.2.2 + u.2.1 i) i a)
    (fun e a => pad m (U e) a.1 a.2) hg ho
  simpa only [unitShiftTable] using h

end Entangled.ContinuousGrid
