module

public import Entangled.BoxLp
public import Entangled.Summation

@[expose] public section

/-!
# Scalar variance on a single edge

This is the two-edge case of the row-energy method. Even when child digits
are correlated, the mean of a function of one edge is a martingale. Its
quadratic increments telescope, and at a single step they can be computed
under independent child digits.
-/

noncomputable section
namespace Entangled
open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

omit [DecidableEq V] in
theorem box_probability (hq : 2 ≤ q) (t : Path V q) : IsProbabilityMeasure (boxMeasure t) := by
  have hμ : ∀ i, IsProbabilityMeasure (cell (base t i) (width t)) :=
    fun i => cell_probability _ (width_pos t hq)
  unfold boxMeasure
  infer_instance

/-- The independent-digit refinement satisfies the required edge laws.
Swapping digit labels in two coordinates shows that every fiber has equal mass. -/
theorem uniform_law (G : Graph V E) (hq : 2 ≤ q) :
    Law G (fun (_ : Path V q) _ => (Fintype.card (Digit V q) : ℝ)⁻¹) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hc : 0 < (Fintype.card (Digit V q) : ℝ) := by
    simp only [Digit, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    positivity
  have hprob : (∑ _ : Digit V q, (Fintype.card (Digit V q) : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  refine ⟨fun _ _ => by positivity, fun _ => hprob, ?_⟩
  intro _ e k
  let f (z : Fin q × Fin q) (d : Digit V q) :=
    if (d (G.left e), d (G.right e)) = z then (Fintype.card (Digit V q) : ℝ)⁻¹ else 0
  have he (z : Fin q × Fin q) : (∑ d, f z d) = ∑ d, f k d := by
    let π : Digit V q ≃ Digit V q :=
      Equiv.piCongrRight (fun i => if i = G.left e then Equiv.swap z.1 k.1
        else Equiv.swap z.2 k.2)
    rw [← π.sum_comp (f z)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hl : π d (G.left e) = Equiv.swap z.1 k.1 (d (G.left e)) := by
      simp [π, Pi.map]
    have hr : π d (G.right e) = Equiv.swap z.2 k.2 (d (G.right e)) := by
      simp [π, Pi.map, (G.distinct e).symm]
    simp only [f, hl, hr, Prod.ext_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have htot : (∑ z, ∑ d, f z d) = 1 := by
    rw [Finset.sum_comm]
    simpa [f] using hprob
  simp_rw [he] at htot
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, ← pow_two] at htot
  exact (eq_div_iff (by positivity : (q : ℝ)^2 ≠ 0)).mpr ((mul_comm _ _).trans htot)

omit [DecidableEq V] in
/-- The conditional mean of a single edge input. -/
def mean (G : Graph V E) (e : E) (F : Plane → ℂ) (t : Path V q) : ℂ :=
  ∫ x, F (edge G e x) ∂boxMeasure t

theorem mean_child_eq (G : Graph V E) (hq : 2 ≤ q) (e : E) (F : Plane → ℂ)
    (hF : MemLp F 2 square) (t : Path V q) {d d' : Digit V q}
    (hl : d (G.left e) = d' (G.left e)) (hr : d (G.right e) = d' (G.right e)) :
    mean G e F (d :: t) = mean G e F (d' :: t) := by
  unfold mean
  rw [← integral_map (measurable_edge G e).aemeasurable (box_edge_memLp G hq e hF (d :: t)).aestronglyMeasurable,
    ← integral_map (measurable_edge G e).aemeasurable (box_edge_memLp G hq e hF (d' :: t)).aestronglyMeasurable,
    box_edge G hq, box_edge G hq]
  simp only [base, width, hl, hr]

/-- Change from the graph law to independent digits in an edge average. -/
theorem edge_average_uniform (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w) (e : E) (t : Path V q)
    (f : Digit V q → ℝ)
    (hf : ∀ d d' : Digit V q, d (G.left e) = d' (G.left e) → d (G.right e) = d' (G.right e) →
      f d = f d') :
    (∑ d, w t d * f d) = ∑ d, (Fintype.card (Digit V q) : ℝ)⁻¹ * f d := by
  let g (z : Fin q × Fin q) := f (fun i => if i = G.left e then z.1 else z.2)
  have hg (d : Digit V q) : g (d (G.left e), d (G.right e)) = f d := by
    apply hf
    · simp
    · simp [(G.distinct e).symm]
  have havg (v : Path V q → Digit V q → ℝ) (hv : Law G v) :
      (∑ d, v t d * f d) = ∑ z : Fin q × Fin q, (1 / (q : ℝ)^2) * g z := by
    calc
      _ = ∑ z : Fin q × Fin q,
          (∑ d, if (d (G.left e), d (G.right e)) = z then v t d else 0) * g z := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        simp [ite_mul, hg]
      _ = _ := by simp_rw [hv.pair]
  exact (havg w hw).trans (havg _ (uniform_law G hq)).symm

theorem variance_uniform (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w) (e : E) (F : Plane → ℂ)
    (hF : MemLp F 2 square) (t : Path V q) :
    (∑ d, w t d * ‖mean G e F (d :: t) - mean G e F t‖^2) =
      ∑ d, (Fintype.card (Digit V q) : ℝ)⁻¹ * ‖mean G e F (d :: t) - mean G e F t‖^2 := by
  apply edge_average_uniform G hq w hw e t
  intro d d' hl hr
  rw [mean_child_eq G hq e F hF t hl hr]

/-- Averaging any integrable edge observable over the children recovers its parent mean. -/
theorem conditional_edge {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (G : Graph V E) (hq : 2 ≤ q) (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (e : E) (f : Plane → B) (hf : ∀ s : Path V q, Integrable (f ∘ edge G e) (boxMeasure s))
    (hm : AEStronglyMeasurable f square) (t : Path V q) :
    (∑ d, w t d • ∫ x, f (edge G e x) ∂boxMeasure (d :: t)) =
      ∫ x, f (edge G e x) ∂boxMeasure t := by
  have he : (generation w 1 t).map (edge G e) = (boxMeasure t).map (edge G e) :=
    (marginal_below G hq w hw 1 t e).trans (box_edge G hq t e).symm
  have ht := hm.mono_ac (box_edge_ac G hq t e)
  have hg : AEStronglyMeasurable f ((generation w 1 t).map (edge G e)) := he.symm ▸ ht
  have havg := integral_map (measurable_edge G e).aemeasurable hg
  rw [he, integral_map (measurable_edge G e).aemeasurable ht, generation,
    integral_finsetSum_measure] at havg
  · rw [havg]
    exact Finset.sum_congr rfl fun d _ => by
      rw [generation, integral_smul_measure, ENNReal.toReal_ofReal (hw.nonneg t d)]
  · intro d _
    exact (hf (d :: t)).smul_measure ENNReal.ofReal_ne_top


theorem mean_child_average (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w) (e : E) (F : Plane → ℂ)
    (hF : MemLp F 2 square) (t : Path V q) :
    (∑ d, w t d • mean G e F (d :: t)) = mean G e F t := by
  refine conditional_edge G hq w hw e F ?_ hF.aestronglyMeasurable t
  intro s
  have := box_probability hq s
  exact ((box_edge_memLp G hq e hF s).comp_of_map
    (measurable_edge G e).aemeasurable).integrable (by norm_num)

/-- The variance identity for a finite conditional expectation. -/
theorem variance_identity {D : Type*} [Fintype D] (w : D → ℝ) (hw : ∑ d, w d = 1)
    (z : D → ℂ) (m : ℂ) (hm : ∑ d, w d • z d = m) :
    (∑ d, w d * ‖z d - m‖^2) = (∑ d, w d * ‖z d‖^2) - ‖m‖^2 := by
  have hm' := congrArg (fun x : ℂ => (x * (starRingEnd ℂ) m).re) hm
  simp only [Finset.sum_mul, smul_mul_assoc, Complex.re_sum, Complex.smul_re,
    smul_eq_mul, Complex.mul_conj, Complex.ofReal_re] at hm'
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hw]
  simp_rw [mul_left_comm (w _) 2, ← Finset.mul_sum, hm']
  ring

theorem sq_integral_eq {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem mean_sq_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖^2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hf.aestronglyMeasurable
  rw [measure_univ, ENNReal.one_rpow, mul_one,
    eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable] at h
  have h' := ENNReal.toReal_mono hf.ne (le_trans (enorm_integral_le_lintegral_enorm f) h)
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h'
  rw [← sq_integral_eq hf]
  exact pow_le_pow_left₀ (norm_nonneg _) h' _

theorem variance_sum (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w) (e : E) (F : Plane → ℂ)
    (hF : MemLp F 2 square) (N : ℕ) :
    (∑ n ∈ Finset.range N, level w n [] (fun t =>
      ∑ d, w t d * ‖mean G e F (d :: t) - mean G e F t‖^2)) ≤
      (eLpNorm F 2 square).toReal^2 := by
  let Ψ (s : Path V q) := ‖mean G e F s‖^2
  let H (s : Path V q) := ∫ x, ‖F (edge G e x)‖^2 ∂boxMeasure s
  have hL (s : Path V q) : MemLp (F ∘ edge G e) 2 (boxMeasure s) :=
    (box_edge_memLp G hq e hF s).comp_of_map (measurable_edge G e).aemeasurable
  have step (s : Path V q) : (∑ d, w s d * H (d :: s)) = H s := by
    refine conditional_edge G hq w hw e (fun x => ‖F x‖^2) ?_ ?_ s
    · intro u
      simpa only [Function.comp_def, ENNReal.toReal_ofNat, Real.rpow_two] using
        (hL u).integrable_norm_rpow (by norm_num) (by norm_num)
    · exact (hF.aestronglyMeasurable.norm.pow 2)
  have he (n : ℕ) : level w n [] H = H [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [level_last]
      simp_rw [step]
      exact ih
  refine (tree_telescope hw.nonneg N _ Ψ ?_).trans ?_
  · intro s _
    exact (variance_identity (w s) (hw.prob s) (fun d => mean G e F (d :: s))
      (mean G e F s) (mean_child_average G hq w hw e F hF s)).le
  · have hΨ : ∀ s, Ψ s ≤ H s := by
      intro s
      have := box_probability hq s
      exact mean_sq_le (hL s)
    refine (sub_le_self _ (sq_nonneg _)).trans
      ((level_mono hw.nonneg N [] fun s _ => hΨ s).trans_eq ?_)
    rw [he, sq_integral_eq hF]
    have hm : AEStronglyMeasurable (fun x => ‖F x‖^2) ((boxMeasure ([] : Path V q)).map
        (edge G e)) := (box_edge_memLp G hq e hF []).aestronglyMeasurable.norm.pow 2
    unfold H
    rw [← integral_map (measurable_edge G e).aemeasurable hm, box_edge G hq]
    rfl

end Entangled
