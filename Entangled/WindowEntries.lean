module

public import Entangled.MoveEdgeStar

/-!
# Measurable entries of the weighted window graph

The variance-two graph, its signed multipliers and the incidence block
matrices depend jointly on the scale, the shift and the centre. The cone
envelopes are continuous on positive scales. Composing with positiveScale
gives measurable entries on the whole parameter space.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set

variable {V E I : Type} [Fintype E] {G : Graph V E} {L : Forms V}
    {P : Set V} {n m : ℕ} (D : WindowData G P L n m)

private theorem param_measurable (L : Forms V) (r : V) :
    Measurable (fun u : Parameter V =>
      (positiveScale u.1, (center L u.2.2 + u.2.1) r)) :=
  (positiveScale_measurable.comp measurable_fst).prodMk
    (((L r).continuous_of_finiteDimensional.measurable.comp measurable_snd.snd).fun_add
      ((measurable_pi_apply r).comp measurable_snd.fst))

private theorem endpoint_param {U : Fin (m+2) → Fin (m+2) → ℝ}
    (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1) (r : V) (x : Fin (m+2)) :
    Measurable (fun u : Parameter V =>
      endpoint n D.τ U x (positiveScale u.1) ((center L u.2.2 + u.2.1) r)) := by
  let J := {s : ℝ × (Fin 1 → ℝ) // 0 < s.1}
  let q (u : Parameter V) : J := ⟨(positiveScale u.1, fun _ => (center L u.2.2 + u.2.1) r),
    positiveScale_pos u.1⟩
  let f (z : J) := Cone.envelope (endpointData n D.τ U x) z.val.1 z.val.2
  have hc := endpoint_control n (Ioc_subset_Icc_self D.cutoff) hU x
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (hc.continuousAt_envelope z.property).comp continuousAt_subtype_val
  have hq : Measurable q := by
    apply Measurable.subtype_mk
    exact (param_measurable L r).fst.prodMk (Measurable.of_eval fun _ =>
      (param_measurable L r).snd)
  exact hf.measurable.comp hq

private theorem left_measurable (x : Fin (m+2)) :
    Measurable (fun u => (D.weights u).left x) :=
  D.endpoint_param (shiftEnvelope_bounds D.unit D.e) (G.right D.e) x

private theorem right_measurable (x : Fin (m+2)) :
    Measurable (fun u => (D.weights u).right x) :=
  D.endpoint_param (U := Function.swap (shiftEnvelope D.U D.e))
    (fun i j => shiftEnvelope_bounds D.unit D.e j i) (G.left D.e) x

theorem graph_μ_measurable (r : V) (x : Fin (m+2)) :
    Measurable (fun u => (D.graph u).μ r x) := by
  change Measurable (fun u => (D.weights u).μ r x)
  simp only [ShiftWeights.μ, Atom.reweight]
  refine (((shiftMass_measurable n m x).comp (param_measurable L r)).mul ?_).mul ?_
  · by_cases h : r = G.left D.e
    · simp only [ite_eq_left h]
      exact (D.left_measurable x).div D.mass_measurable
    · simp only [ite_eq_right h]
      exact measurable_const
  · by_cases h : r = G.right D.e
    · simp only [ite_eq_left h]
      exact (D.right_measurable x).div D.mass_measurable
    · simp only [ite_eq_right h]
      exact measurable_const

theorem graph_σ_measurable (r : V) (x : Fin (m+2)) :
    Measurable (fun u => (D.graph u).σ r x) := by
  simp only [graph, ShiftWeights.toLocal]
  simpa only [Function.comp_def] using
    (unitShiftMask_measurable n m P r x).comp (param_measurable L r)

theorem graph_F_measurable (e : E) (x : Fin (m+2) × Fin (m+2)) :
    Measurable (fun u => (D.graph u).F e x) := by
  change Measurable (fun u => ((D.weights u).F e x).re)
  by_cases h : e = D.e
  · simp only [ShiftWeights.F, Atom.change, ite_eq_left h,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact measurable_const.mul (D.mass_measurable.div
      ((D.left_measurable x.1).mul (D.right_measurable x.2)))
  · simp only [ShiftWeights.F, Atom.change, ite_eq_right h]
    exact measurable_const

theorem graph_bounded_measurable (e : E) (x y : Fin (m+2)) :
    Measurable (fun u => (D.weights u).boundedAt D.K e x y) := by
  by_cases h : e = D.e
  · simp only [ShiftWeights.boundedAt, ite_eq_left h]
    exact (D.graph_F_measurable e (x,y)).div_const _
  · simp only [ShiftWeights.boundedAt, ite_eq_right h]
    exact D.graph_F_measurable e (x,y)

theorem graph_op_measurable [Fintype I] {r : V} (A : IncidentBlock G r I)
    (x : Fin (m+2)) (y : I → Fin (m+2)) :
    Measurable (fun u => A.op (D.weights u) (fun _ => 2) D.K x y) := by
  have hk (j : I) : Measurable (fun u => A.kernel (D.weights u) D.K j x (y j)) := by
    unfold IncidentBlock.kernel
    by_cases hj : G.left (A.edge j) = r
    · simp only [ite_eq_left hj]
      exact D.graph_bounded_measurable _ _ _
    · simp only [ite_eq_right hj, Function.swap]
      exact D.graph_bounded_measurable _ _ _
  simp only [IncidentBlock.op, ShiftWeights.massAt_two, Spectral.massBlock, Matrix.of_apply]
  refine ((D.graph_μ_measurable r x).sqrt.mul (Finset.measurable_fun_prod _ fun j _ => hk j)).mul ?_
  exact Finset.measurable_fun_prod _ fun j _ => (D.graph_μ_measurable (A.other j) (y j)).sqrt

end Entangled.ContinuousGrid.WindowData
