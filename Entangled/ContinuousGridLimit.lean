module

public import Entangled.ContinuousGridCellsBase
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sampling Schwartz functions inside a finite square

This adapts the proof in `GridLimit.lean` to Lebesgue measure restricted
to $[-N,N)^2$. Uniform boundedness on the plane supplies a constant
dominating function on every fixed square.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap

theorem sample_memLp (N : ℕ) (g : 𝓢(Plane, ℂ)) {f : Plane → Plane} (hf : Measurable f)
    (p : ℝ≥0∞) : MemLp (g ∘ f) p (volume.restrict (box N)) := by
  exact MemLp.of_bound (g.continuous.measurable.comp hf).aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 g)
    (Eventually.of_forall fun x => SchwartzMap.norm_le_seminorm ℝ g (f x))

theorem sample_limit (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ 0) (hp' : p ≠ ∞)
    (g : 𝓢(Plane, ℂ)) (r : ℕ → Plane → Plane) (hm : ∀ n, Measurable (r n))
    (ht : ∀ᵐ x ∂(volume.restrict (box N)), Tendsto (fun n => r n x) atTop (𝓝 x)) :
    Tendsto (fun n => (sample_memLp N g (hm n) p).toLp _) atTop
      (𝓝 ((sample_memLp N g measurable_id p).toLp _)) := by
  have hpos := ENNReal.toReal_pos hp hp'
  let u (n : ℕ) (x : Plane) := ‖g (r n x) - g x‖ ^ p.toReal
  let B := SchwartzMap.seminorm ℝ 0 0 g
  have hlim : Tendsto (fun n => ∫ x, u n x ∂(volume.restrict (box N))) atTop (𝓝 0) := by
    have hu (n : ℕ) : AEStronglyMeasurable (u n) (volume.restrict (box N)) :=
      (((g.continuous.measurable.comp (hm n)).sub
        g.continuous.measurable).norm.pow_const _).aestronglyMeasurable
    have hb (n : ℕ) : ∀ᵐ x ∂(volume.restrict (box N)), ‖u n x‖ ≤ (B + B) ^ p.toReal := by
      refine Eventually.of_forall fun x => ?_
      unfold u
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (SchwartzMap.norm_le_seminorm ℝ g _) (SchwartzMap.norm_le_seminorm ℝ g _)))
        hpos.le
    have hc : ∀ᵐ x ∂(volume.restrict (box N)), Tendsto (fun n => u n x) atTop (𝓝 ((fun _ => (0:ℝ)) x)) := by
      filter_upwards [ht] with x hx
      have hh := ((g.continuous.continuousAt.tendsto.comp hx).sub
        (tendsto_const_nhds (x := g x))).norm.rpow_const (Or.inr hpos.le)
      simpa only [u, Function.comp_def, sub_self, norm_zero, Real.zero_rpow hpos.ne'] using hh
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ => (B + B) ^ p.toReal) hu (integrable_const _) hb hc
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have he (n : ℕ) : eLpNorm ((g ∘ r n) - (g ∘ id)) p (volume.restrict (box N)) =
      ENNReal.ofReal ((∫ x, u n x ∂(volume.restrict (box N))) ^ p.toReal⁻¹) :=
    MemLp.eLpNorm_eq_integral_rpow_norm hp hp'
      ((sample_memLp N g (hm n) p).sub (sample_memLp N g measurable_id p))
  simp_rw [he]
  simpa only [Real.zero_rpow (inv_pos.mpr hpos).ne', ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (hlim.rpow_const (Or.inr (inv_pos.mpr hpos).le))

end Entangled.ContinuousGrid
