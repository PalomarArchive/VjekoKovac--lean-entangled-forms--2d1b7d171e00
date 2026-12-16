module

public import Entangled.ContinuousGridCellsBase
public import Entangled.ContinuousReduction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Zero extension and exhaustion by bounded squares

An input on the restricted measure space is identified isometrically
with its zero extension. For every finite exponent at least one, these
subspaces together are dense in the full plane space.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Filter Set
open scoped ENNReal Topology

abbrev onBox (n : ℕ) := volume.restrict (box n)

def extend (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (onBox n) →ₗᵢ[ℝ] Lp ℂ p (volume : Measure Plane) where
  toFun g := ((memLp_indicator_iff_restrict (box_measurable n).nullMeasurableSet).mpr
    (Lp.memLp g)).toLp _
  map_add' := by
    intro g h
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    have he := (ae_eq_restrict_iff_indicator_ae_eq (box_measurable n)).mp (Lp.coeFn_add g h)
    refine he.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    change (box n).indicator (fun x => g x + h x) =ᵐ[volume] _
    rw [Set.indicator_add]
    exact ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm
  map_smul' := by
    intro c g
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    have he := (ae_eq_restrict_iff_indicator_ae_eq (box_measurable n)).mp (Lp.coeFn_smul c g)
    refine he.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    change (box n).indicator (fun x => c • g x) =ᵐ[volume] _
    rw [Set.indicator_const_smul]
    exact ((MemLp.coeFn_toLp _).fun_comp (fun z : ℂ => c • z)).symm
  norm_map' := by
    intro g
    change ‖MemLp.toLp _ ((memLp_indicator_iff_restrict (box_measurable n).nullMeasurableSet).mpr
      (Lp.memLp g))‖ = _
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict (box_measurable n).nullMeasurableSet,
      Lp.norm_def]

theorem extend_ae (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : Lp ℂ p (onBox n)) :
    extend n p g =ᵐ[volume] (box n).indicator (g : Plane → ℂ) :=
  MemLp.coeFn_toLp ((memLp_indicator_iff_restrict (box_measurable n).nullMeasurableSet).mpr
    (Lp.memLp g))

def restrictInput (n : ℕ) {p : ℝ≥0∞} (g : Lp ℂ p (volume : Measure Plane)) : Lp ℂ p (onBox n) :=
  ((Lp.memLp g).mono_measure Measure.restrict_le_self).toLp _

theorem eventually_mem (x : Plane) : ∀ᶠ n : ℕ in atTop, x ∈ box n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x.1|),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x.2|)] with n hn hn'
  rw [abs_lt] at hn hn'
  exact ⟨⟨hn.1.le, hn.2⟩, ⟨hn'.1.le, hn'.2⟩⟩

theorem truncation_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ 0) (hp' : p ≠ ∞)
    (g : Lp ℂ p (volume : Measure Plane)) :
    Tendsto (fun n => extend n p (restrictInput n g)) atTop (𝓝 g) := by
  have he (n : ℕ) : extend n p (restrictInput n g) =ᵐ[volume]
      (box n).indicator (g : Plane → ℂ) :=
    (extend_ae n _).trans ((ae_eq_restrict_iff_indicator_ae_eq (box_measurable n)).mp
      (MemLp.coeFn_toLp _))
  let v (n : ℕ) := (box n).indicator (g : Plane → ℂ) - (g : Plane → ℂ)
  have hv (n : ℕ) : MemLp (v n) p volume :=
    ((Lp.memLp g).indicator (box_measurable n).nullMeasurableSet).sub (Lp.memLp g)
  have hpos := ENNReal.toReal_pos hp hp'
  have hl : Tendsto (fun n => ∫ x, ‖v n x‖ ^ p.toReal) atTop (𝓝 0) := by
    have hu (n : ℕ) : AEStronglyMeasurable (fun x => ‖v n x‖ ^ p.toReal) volume :=
      ((hv n).aemeasurable.norm.pow_const _).aestronglyMeasurable
    have hb (n : ℕ) : ∀ᵐ x ∂volume, ‖‖v n x‖ ^ p.toReal‖ ≤ ‖g x‖ ^ p.toReal := by
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hpos.le
      by_cases hx : x ∈ box n <;> simp [v, hx]
    have hc : ∀ᵐ x ∂volume, Tendsto (fun n => ‖v n x‖ ^ p.toReal) atTop (𝓝 ((fun _ => (0:ℝ)) x)) := by
      filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem x] with n hn
      simp [v, hn, Real.zero_rpow hpos.ne']
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x => ‖g x‖ ^ p.toReal) hu ((Lp.memLp g).integrable_norm_rpow hp hp') hb hc
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hu (n : ℕ) : eLpNorm (⇑(extend n p (restrictInput n g)) - (g : Plane → ℂ)) p volume =
      ENNReal.ofReal ((∫ x, ‖v n x‖ ^ p.toReal) ^ p.toReal⁻¹) :=
    (eLpNorm_congr_ae ((he n).sub Filter.EventuallyEq.rfl)).trans
      (MemLp.eLpNorm_eq_integral_rpow_norm hp hp' (hv n))
  simp_rw [hu]
  simpa only [Real.zero_rpow (inv_pos.mpr hpos).ne', ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (hl.rpow_const (Or.inr (inv_pos.mpr hpos).le))

end Entangled.ContinuousGrid
