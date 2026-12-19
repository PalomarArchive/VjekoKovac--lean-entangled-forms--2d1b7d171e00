module

public import Entangled.PlaneIBPPair
public import Entangled.PlaneScaleWindow

/-!
# An integrable edge envelope on a scaled window

For §6.2 it suffices to integrate the product of two enlarged masses
at transverse vertices. The spatial integral is uniform in the shift
and in the scale, leaving only the first moment of the independent
shift and the reciprocal scale on a finite positive interval.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set

variable {V E : Type} [Fintype V] [Fintype E] {a β t : ℝ} (G : Graph V E) (L : Forms V)
    (hL : Transverse G L) {r i : V} (hj : Joined G r i) (n m : ℕ) (hn : 0 < n)

theorem boundedPair_scaled_measurable (r i : V) :
    Measurable (fun p : ScaledPoint V =>
      boundedPair n m p.1 ((center L p.2.1 + p.1 • p.2.2) r)
        ((center L p.2.1 + p.1 • p.2.2) i)) := by
  have hc : Measurable (fun p : ScaledPoint V => center L p.2.1 + p.1 • p.2.2) :=
    ((measurable_center L).comp measurable_snd.fst).add (measurable_fst.smul measurable_snd.snd)
  exact boundedPair_measurable n m measurable_fst ((measurable_pi_apply r).comp hc)
    ((measurable_pi_apply i).comp hc)

include hL hj hn

theorem boundedPair_current (ht : 0 < t) (hβ : 0 < β) :
    Integrable (fun x : Plane × (V → ℝ) =>
      boundedPair n m t ((center L x.1 + t • x.2) r) ((center L x.1 + t • x.2) i) *
        (shiftForce x.2 * shiftDensity β x.2)) := by
  obtain ⟨B,hB,h⟩ := boundedPair_budget G L hL hj n m hn
  exact (plane_force_integral hβ _
    ((boundedPair_scaled_measurable L n m r i).comp measurable_prodMk_left)
    (fun _ => boundedPair_nonneg n m ht _ _) hB (fun u => h t ht (t • u))).1

theorem boundedPair_window (ha : 0 < a) (b : ℝ) (hβ : 0 < β) :
    Integrable (fun p : ScaledPoint V =>
      boundedPair n m p.1 ((center L p.2.1 + p.1 • p.2.2) r) ((center L p.2.1 + p.1 • p.2.2) i) *
        (shiftForce p.2.2 * shiftDensity β p.2.2) / p.1) (scaledBase V a b) := by
  obtain ⟨B,hB,h⟩ := boundedPair_budget G L hL hj n m hn
  let R (p : ScaledPoint V) := boundedPair n m p.1 ((center L p.2.1 + p.1 • p.2.2) r)
    ((center L p.2.1 + p.1 • p.2.2) i)
  let d (u : V → ℝ) := shiftForce u * shiftDensity β u
  let P (p : ScaledPoint V) := R p * d p.2.2 / p.1
  have hm : Measurable P := ((boundedPair_scaled_measurable L n m r i).mul
    ((shiftForce_measurable.mul (shiftDensity_measurable β)).comp measurable_snd.snd)).div
      measurable_fst
  have hP (s : ℝ) (hs : 0 < s) (x : Plane × (V → ℝ)) : 0 ≤ P (s,x) :=
    div_nonneg (mul_nonneg (boundedPair_nonneg n m hs _ _)
      (mul_nonneg (shiftForce_nonneg _) (shiftDensity_pos hβ _).le)) hs.le
  let C := B.toReal * shiftLoss V β
  have hC : IntegrableOn (fun s => C / s) (Ioc a b) volume := by
    refine ContinuousOn.integrableOn_Icc (f := fun s => C / s) (a := a) (b := b) ?_
      |>.mono_set Ioc_subset_Icc_self
    exact continuousOn_const.div continuousOn_id (fun _ hs => (ha.trans_le hs.1).ne')
  refine (integrable_prod_iff (μ := volume.restrict (Ioc a b)) (ν := volume)
    hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (boundedPair_current G L hL hj n m hn (ha.trans hs.1) hβ).div_const s
  · refine Integrable.mono' hC hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' := ha.trans hs.1
    have hu := (plane_force_integral hβ (fun x => R (s,x))
      ((boundedPair_scaled_measurable L n m r i).comp measurable_prodMk_left)
      (fun _ => boundedPair_nonneg n m hs' _ _) hB (fun u => h s hs' (s • u))).2
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Real.norm_of_nonneg (hP s hs' _)]
    change (∫ x, R (s,x) * d x.2 / s) ≤ C / s
    rw [integral_div]
    exact div_le_div_of_nonneg_right hu hs'.le

end Entangled.ContinuousGrid
