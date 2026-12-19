module

public import Entangled.PlaneIBPQ

/-!
# Measurability in the integrated heat identity

All four integrands of Model.FiniteWindow have a.e. strongly
measurable representatives on their respective domains for an
admissible functional. Measurability uses no estimates at infinity.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData.Admissible
open MeasureTheory Set Transport
open scoped Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} {D : WindowData G P L n m}
    {r : V} {β a t : ℝ} {α : V → ℝ} {hα : ∀ i, α i ∈ Icc (1:ℝ) 2}
    {F : Functional V m} (h : D.Admissible r β hα F)

include h

theorem energy_continuous :
    ContinuousOn (Function.uncurry (value L (D.model r β hα F).energy))
      {p : ScaledPoint V | 0 < p.1} := by
  have hpos : ∀ i, 0 < α i := fun i => zero_lt_one.trans_le (hα i).1
  have hs (t : ℝ) (p : V → ℝ) (ht : 0 < t) :=
    WeightData.energy_C1 n α hpos F (D.data_pos ht p) ht p (h.smooth t p ht)
  exact pull_continuousOn n _ _ D.cutoff (shiftEnvelope_bounds D.unit D.e) hs L

theorem current_continuous (i : V) :
    ContinuousOn (Function.uncurry (value L ((D.model r β hα F).current i)))
      {p : ScaledPoint V | 0 < p.1} := by
  have hpos : ∀ i, 0 < α i := fun i => zero_lt_one.trans_le (hα i).1
  have hs (t : ℝ) (p : V → ℝ) (ht : 0 < t) :=
    WeightData.current_C1 n α hpos F (D.data_pos ht p) ht p (h.smooth t p ht) i
  exact pull_continuousOn n _ _ D.cutoff (shiftEnvelope_bounds D.unit D.e) hs L

theorem change_aesm (ha : 0 < a) (b : ℝ) :
    AEStronglyMeasurable (Function.uncurry (D.model r β hα F).change) (scaledBase V a b) := by
  have hm := scaled_deriv_aesm ha b h.energy_continuous
  exact hm.mul (((shiftDensity_measurable β).comp measurable_snd.snd).aestronglyMeasurable)

theorem current_aesm (ht : 0 < t) (i : V) :
    AEStronglyMeasurable (fun x => value L ((D.model r β hα F).current i) t x *
      shiftDensity β x.2) volume := by
  have hm : Continuous (value L ((D.model r β hα F).current i) t) :=
    (h.current_continuous i).comp_continuous (f := fun x => (t,x)) (by fun_prop) (fun _ => ht)
  exact hm.measurable.aestronglyMeasurable.mul
    (((shiftDensity_measurable β).comp measurable_snd).aestronglyMeasurable)

theorem flow_aesm (ha : 0 < a) (b : ℝ) (i : V) :
    AEStronglyMeasurable (Function.uncurry ((D.model r β hα F).flows i)) (scaledBase V a b) := by
  let T := D.model r β hα F
  have hA := (scaled_aesm_of_continuous ha b (h.current_continuous i)).aemeasurable
  have hu : Measurable (fun p : ScaledPoint V => p.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  have hs := (T.spatial_measurable i).aemeasurable (μ := scaledBase V a b)
  exact (((hs.add (hu.aemeasurable.mul hA)).mul
    (((shiftDensity_measurable β).comp measurable_snd.snd).aemeasurable)).div
      measurable_fst.aemeasurable).aestronglyMeasurable

end Entangled.ContinuousGrid.WindowData.Admissible
