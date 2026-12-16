module

public import Entangled.BoxMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Testing a finite dyadic truncation on sampled Schwartz functions

A sequence of measurable coordinate maps converging almost everywhere to
the identity gives Lᵖ convergence of every sampled Schwartz function on
the unit square. This uses the finite mass of the square and works for any
finite exponent at least one. The multilinear test bound then extends by
Mathlib's density of Schwartz functions in Lᵖ.
-/

@[expose] public noncomputable section
namespace Entangled.Grid
open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap

private theorem finite_square : IsFiniteMeasure square := by
  have := cell_probability 0 zero_lt_one
  unfold square
  infer_instance

/-- Composition need not preserve the square, since Schwartz functions
are bounded on the entire plane. -/
theorem sample_memLp (g : 𝓢(Plane, ℂ)) {f : Plane → Plane} (hf : Measurable f)
    (p : ℝ≥0∞) : MemLp (g ∘ f) p square := by
  have := finite_square
  exact MemLp.of_bound (g.continuous.measurable.comp hf).aestronglyMeasurable
    (SchwartzMap.seminorm ℝ 0 0 g)
    (Eventually.of_forall fun x => SchwartzMap.norm_le_seminorm ℝ g (f x))

theorem sample_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ 0) (hp' : p ≠ ∞)
    (g : 𝓢(Plane, ℂ)) (r : ℕ → Plane → Plane) (hm : ∀ n, Measurable (r n))
    (ht : ∀ᵐ x ∂square, Tendsto (fun n => r n x) atTop (𝓝 x)) :
    Tendsto (fun n => (sample_memLp g (hm n) p).toLp _) atTop
      (𝓝 ((sample_memLp g measurable_id p).toLp _)) := by
  have := finite_square
  have hpos := ENNReal.toReal_pos hp hp'
  let u (n : ℕ) (x : Plane) := ‖g (r n x) - g x‖ ^ p.toReal
  let B := SchwartzMap.seminorm ℝ 0 0 g
  have hlim : Tendsto (fun n => ∫ x, u n x ∂square) atTop (𝓝 0) := by
    have hu (n : ℕ) : AEStronglyMeasurable (u n) square :=
      (((g.continuous.measurable.comp (hm n)).sub
        g.continuous.measurable).norm.pow_const _).aestronglyMeasurable
    have hb (n : ℕ) : ∀ᵐ x ∂square, ‖u n x‖ ≤ (B + B) ^ p.toReal := by
      refine Eventually.of_forall fun x => ?_
      unfold u
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (SchwartzMap.norm_le_seminorm ℝ g _) (SchwartzMap.norm_le_seminorm ℝ g _)))
        hpos.le
    have hc : ∀ᵐ x ∂square, Tendsto (fun n => u n x) atTop (𝓝 ((fun _ => (0:ℝ)) x)) := by
      filter_upwards [ht] with x hx
      have hh := ((g.continuous.continuousAt.tendsto.comp hx).sub
        (tendsto_const_nhds (x := g x))).norm.rpow_const (Or.inr hpos.le)
      simpa only [u, Function.comp_def, sub_self, norm_zero, Real.zero_rpow hpos.ne'] using hh
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ => (B + B) ^ p.toReal) hu (integrable_const _) hb hc
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have he (n : ℕ) : eLpNorm ((g ∘ r n) - (g ∘ id)) p square =
      ENNReal.ofReal ((∫ x, u n x ∂square) ^ p.toReal⁻¹) :=
    MemLp.eLpNorm_eq_integral_rpow_norm hp hp'
      ((sample_memLp g (hm n) p).sub (sample_memLp g measurable_id p))
  simp_rw [he]
  simpa only [Real.zero_rpow (inv_pos.mpr hpos).ne', ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (hlim.rpow_const (Or.inr (inv_pos.mpr hpos).le))

variable {E : Type} [Fintype E]

/-- Passing from sampled smooth inputs to all original edge Lᵖ spaces.
The same constant must work for all sampling levels. -/
theorem via_samples {p : E → ℝ} (hp : Holder p) [∀ i, Fact (1 ≤ ENNReal.ofReal (p i))]
    (T : ContinuousMultilinearMap ℝ (InputSpace p) ℝ) (C : ℝ)
    (r : ℕ → Plane → Plane) (hm : ∀ n, Measurable (r n))
    (ht : ∀ᵐ x ∂square, Tendsto (fun n => r n x) atTop (𝓝 x))
    (h : ∀ (g : E → 𝓢(Plane,ℂ)) (n : ℕ) (hg : Inputs p (fun i => (g i) ∘ r n) square),
      ‖T (fun i => (hg i).toLp _)‖ ≤ C * ∏ i, ‖(hg i).toLp _‖)
    (m : ∀ i, InputSpace p i) : ‖T m‖ ≤ C * ∏ i, ‖m i‖ := by
  have := finite_square
  let j (i : E) (g : 𝓢(Plane, ℂ)) : InputSpace p i :=
    SchwartzMap.toLpCLM ℝ ℂ (ENNReal.ofReal (p i)) square g
  have hd : DenseRange (Pi.map j) :=
    DenseRange.piMap fun i => SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  have hc : IsClosed {v | ‖T v‖ ≤ C * ∏ i, ‖v i‖} :=
    isClosed_le T.cont.norm
      (continuous_const.mul (continuous_finsetProd Finset.univ (fun i _ => (continuous_apply i).norm)))
  apply hd.induction_on (p := fun v => ‖T v‖ ≤ C * ∏ i, ‖v i‖) m hc
  intro g
  have hg (n : ℕ) : Inputs p (fun i => (g i) ∘ r n) square :=
    fun i => sample_memLp (g i) (hm n) _
  let f (n : ℕ) (i : E) : InputSpace p i := (hg n i).toLp _
  have hf : Tendsto f atTop (𝓝 (Pi.map j g)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact sample_limit (ENNReal.ofReal_pos.mpr (zero_lt_one.trans (hp.interior i))).ne'
      ENNReal.ofReal_ne_top (g i) r hm ht
  exact hc.mem_of_tendsto hf (Eventually.of_forall fun n => h g n (hg n))

end Entangled.Grid
