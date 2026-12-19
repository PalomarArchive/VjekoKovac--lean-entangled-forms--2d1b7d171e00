module

public import Entangled.ShiftGrowth

/-!
# Joint regularity of the frozen Gaussian reference

On the interior labels the integration variables lie in a bounded set.
On the exterior label subtract the other masses from one, and their
variations from zero. This also covers a degenerate grid. No uniform
lower bound on the Gaussian masses enters these estimates.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal

private theorem cell_parametric {n m : ℕ} (a : Fin (m+2)) (ha : a ≠ 0)
    (F : (ℝ × ℝ) → ℝ → ℝ)
    (hf : ∀ y : (ℝ × ℝ) × ℝ, 0 < y.1.1 → ContDiffAt ℝ 1 (Function.uncurry F) y)
    (hint : ∀ z : ℝ × ℝ, 0 < z.1 → Integrable (F z) (cellMeasure n m a))
    (z : ℝ × ℝ) (hz : 0 < z.1) :
    ContDiffAt ℝ 1 (fun w => ∫ x, F w x ∂cellMeasure n m a) z := by
  let μ := cellMeasure n m a
  have : IsFiniteMeasure μ := by
    have hs : symbol n m ⁻¹' {a} ⊆ Ico (-(n:ℝ)) n := by
      intro x hx
      by_contra hn
      have hh : symbol n m x = a := hx
      exact ha (hh.symm.trans (ite_eq_right hn))
    refine ⟨?_⟩
    dsimp only [μ, cellMeasure]
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hs).trans_lt (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
  let D (w : ℝ × ℝ) (x : ℝ) := fderiv ℝ (fun u => F u x) w
  have hd (w : ℝ × ℝ) (hw : 0 < w.1) (x : ℝ) :
      HasFDerivAt (fun u => F u x) (D w x) w :=
    ((hf (w,x) hw).differentiableAt_one.comp w
      (f := fun u => (u,x)) (by fun_prop)).hasFDerivAt
  have hD (v : (ℝ × ℝ) × ℝ) (hv : 0 < v.1.1) :
      ContinuousAt (Function.uncurry D) v := by
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
    exact ContDiffAt.fderiv (m := 0) (n := 1) (f := fun x w => F w x.2) (g := Prod.fst)
      ((hf (v.1,v.2) hv).comp (v, v.1)
        (f := fun p : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => (p.2, p.1.2)) (by fun_prop))
      contDiffAt_fst (by norm_num)
  have hme (w : ℝ × ℝ) (hw : 0 < w.1) : AEStronglyMeasurable (D w) μ := by
    apply Continuous.aestronglyMeasurable
    exact continuous_iff_continuousAt.mpr fun x =>
      (hD (w,x) hw).comp (f := fun y => (w,y)) (by fun_prop)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (continuousAt_fst.eventually (lt_mem_nhds hz))
  have hpos (w : ℝ × ℝ) (hw : w ∈ ball z r) : 0 < w.1 :=
    hsub (ball_subset_closedBall hw)
  have hcc : IsCompact (closedBall z r ×ˢ Icc (-(n:ℝ)) n) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hcc.exists_bound_of_continuousOn (f := Function.uncurry D)
    (fun v hv => (hD v (hsub hv.1)).continuousWithinAt)
  have hbound : ∀ᵐ x ∂μ, ∀ w ∈ ball z r, ‖D w x‖ ≤ C := by
    filter_upwards [cellMeasure_bounded n m ha] with x hx w hw
    exact hC (w,x) ⟨ball_subset_closedBall hw, abs_le.mp hx⟩
  have hc : Integrable (fun _ : ℝ => C) μ := integrable_const _
  refine contDiffAt_one_iff.mpr ⟨fun w => ∫ x, D w x ∂μ, ball z r, ball_mem_nhds _ hr, ?_, ?_⟩
  · exact continuousOn_of_dominated (F := D) (fun w hw => hme w (hpos w hw))
      (fun w hw => hbound.mono fun _ h => h w hw) hc
      (ae_of_all _ fun x w hw =>
        ((hD (w,x) (hpos w hw)).comp (f := fun y => (y,x)) (by fun_prop)).continuousWithinAt)
  · intro w hw
    have hb := isOpen_ball.mem_nhds hw
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
      hb (Filter.Eventually.mono hb fun v hv => (hint v (hpos v hv)).1) (hint w (hpos w hw))
      (hme w (hpos w hw)) hbound hc (ae_of_all _ fun x v hv => hd v (hpos v hv) x)

private theorem all_cells {m : ℕ} (F : Fin (m+2) → (ℝ × ℝ) → ℝ) (c : ℝ)
    (h : ∀ w : ℝ × ℝ, 0 < w.1 → ∑ i, F i w = c)
    {z : ℝ × ℝ} (hz : 0 < z.1) (hint : ∀ i, i ≠ 0 → ContDiffAt ℝ 1 (F i) z)
    (i : Fin (m+2)) : ContDiffAt ℝ 1 (F i) z := by
  by_cases hi : i = 0
  · subst i
    have hs : ContDiffAt ℝ 1 (fun v => ∑ j ∈ univ.erase 0, F j v) z :=
      ContDiffAt.sum fun j hj => hint j (mem_erase.mp hj).1
    refine ((contDiffAt_const (c := c)).sub hs).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hz)] with w hw
    exact eq_sub_of_add_eq ((add_sum_erase _ (fun j => F j w) (mem_univ 0)).trans (h w hw))
  exact hint i hi

theorem sum_cellMass (n m : ℕ) {s : ℝ} (hs : 0 < s) (p : ℝ) :
    ∑ i, gaussianCell (cellMeasure n m i) s p = 1 := by
  have h := (sum_fibre n m (Heat.g_integrable hs) p).trans (Heat.g_mass hs)
  simpa only [fibre, integral_indicator (symbol_measurable n m (measurableSet_singleton _)),
    cellMeasure, gaussianCell] using h

theorem sum_cellFirst (n m : ℕ) {s : ℝ} (hs : 0 < s) (p : ℝ) :
    ∑ i, gaussianCellFirst (cellMeasure n m i) s p = 0 := by
  have hh : HasDerivAt (fun u => ∑ i, gaussianCell (cellMeasure n m i) s u)
      (∑ i, gaussianCellFirst (cellMeasure n m i) s p) p :=
    HasDerivAt.fun_sum fun i _ => (gaussianCell_first Measure.restrict_le_self hs p).2
  simp_rw [sum_cellMass n m hs] at hh
  exact hh.unique (hasDerivAt_const _ _)

theorem cellMass_C1 (n m : ℕ) (i : Fin (m+2)) {z : ℝ × ℝ} (hz : 0 < z.1) :
    ContDiffAt ℝ 1 (fun w : ℝ × ℝ => gaussianCell (cellMeasure n m i) w.1 w.2) z := by
  refine all_cells (fun i w => gaussianCell (cellMeasure n m i) w.1 w.2) 1
    (fun _ hw => sum_cellMass n m hw _) hz (fun j hj => ?_) i
  exact cell_parametric (n := n) j hj (fun w x => Heat.g w.1 (x-w.2))
    (fun w hw => by unfold Function.uncurry Heat.g; fun_prop (disch := positivity))
    (fun w hw => ((Heat.g_integrable hw).comp_sub_right w.2).mono_measure
      Measure.restrict_le_self) z hz

theorem cellFirst_C1 (n m : ℕ) (i : Fin (m+2)) {z : ℝ × ℝ} (hz : 0 < z.1) :
    ContDiffAt ℝ 1 (fun w : ℝ × ℝ => gaussianCellFirst (cellMeasure n m i) w.1 w.2) z := by
  refine all_cells (fun i w => gaussianCellFirst (cellMeasure n m i) w.1 w.2) 0
    (fun _ hw => sum_cellFirst n m hw _) hz (fun j hj => ?_) i
  exact cell_parametric (n := n) j hj (fun w x => (x-w.2)/w.1 * Heat.g w.1 (x-w.2))
    (fun w hw => by unfold Function.uncurry Heat.g; fun_prop (disch := positivity))
    (fun w hw => (gaussianCell_first Measure.restrict_le_self hw w.2).1) z hz

end Entangled.ContinuousGrid
