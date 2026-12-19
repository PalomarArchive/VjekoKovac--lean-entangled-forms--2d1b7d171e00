module

public import Entangled.PlaneColumnAdmissible

/-!
# Both endpoint bounds in the plane model

At fixed scale the model operators are literally the normalized
incidence matrices used to charge one edge per block in §4.3.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Spectral Matrix Transport MeasureTheory
open scoped ENNReal

variable {V E I J : Type} [DecidableEq V] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r : V} (A : IncidentBlock G r I) (B : IncidentBlock G r J)
    {δ t : ℝ} (β : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)

omit [Fintype I] in
theorem starKernel_data (ht : 0 < t) (p : V → ℝ) :
    D.starKernel A (D.data (t,p)) = A.kernel
      (coneWeights G D.e D.U n p ht D.cutoff D.unit) D.K := by
  let C := coneWeights G D.e D.U n p ht D.cutoff D.unit
  let W := D.data (t,p)
  have hl (x) : W.2 (G.left D.e) x = C.left x := by
    simp only [W, C, data, coneData, coneWeights, ite_true]
  have hr (x) : W.2 (G.right D.e) x = C.right x := by
    simp only [W, C, data, coneData, coneWeights, ite_eq_right (G.distinct D.e).symm, ite_true]
  funext j x y
  change D.starKernel A W j x y = A.kernel C D.K j x y
  unfold starKernel
  by_cases hj : A.edge j = D.e
  · rw [ite_eq_left ((A.mark_eq_some D.e j).mpr hj)]
    have he (a b) : C.boundedAt D.K D.e a b =
        (shiftInput D.U D.e (a,b)).re * (W.1 / (C.left a * C.right b) / (4/D.τ^2)) := by
      simp only [ShiftWeights.boundedAt, ShiftWeights.F, Atom.change, ite_true, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_div_assoc]
      rfl
    by_cases hrow : G.left (A.edge j) = r
    · simp only [IncidentBlock.kernel, IncidentBlock.raw, IncidentBlock.other, ite_eq_left hrow]
      rw [hj] at hrow ⊢
      rw [← hrow, hl, hr]
      exact (he _ _).symm
    · have hrow' := (A.incident j).resolve_left hrow
      simp only [IncidentBlock.kernel, IncidentBlock.raw, IncidentBlock.other,
        ite_eq_right hrow, Function.swap]
      rw [hj] at hrow' ⊢
      rw [← hrow', hr, hl, mul_comm (C.right x)]
      exact (he _ _).symm
  · rw [ite_eq_right (mt (A.mark_eq_some D.e j).mp hj), mul_one]
    unfold IncidentBlock.kernel IncidentBlock.raw
    split <;> simp only [Function.swap, ShiftWeights.boundedAt, ShiftWeights.F, Atom.change,
      ite_eq_right hj, mul_one]

theorem starOperator_data (ht : 0 < t) (p : V → ℝ) :
    D.starOperator A (D.data (t,p))
      (((D.data (t,p)).reference n α (fun i => zero_lt_one.trans_le (hα i).1)).mass t p) =
      A.op (coneWeights G D.e D.U n p ht D.cutoff D.unit) α D.K := by
  rw [starOperator, D.data_mass hα ht p, D.starKernel_data A ht p]
  rfl

variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (hd : 0 < δ) (hd' : δ ≤ 1/2)

include hτ hm hn hS hL hd hd'

theorem star_endpoint_model (i : I) (ht : 0 < t) :
    (D.model r β hα (D.starFunctional A δ)).Endpoint t (ENNReal.ofReal (starLog G δ) *
        (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)))) := by
  intro u
  refine le_trans ?_ (D.star_endpoint S hτ hm hn hS hL ht (t • u) α hα hd hd' A i)
  refine lintegral_mono fun z => le_of_eq ?_
  let p := center L z + t • u
  let W := coneWeights G D.e D.U n p ht D.cutoff D.unit
  change ENNReal.ofReal |W.mass * potential δ (D.starOperator A (D.data (t,p))
    (((D.data (t,p)).reference n α (fun i => zero_lt_one.trans_le (hα i).1)).mass t p))| = _
  rw [D.starOperator_data A hα ht p, abs_mul, abs_of_pos W.mass_pos]

theorem join_endpoint_model (i : I) (j : J) (ht : 0 < t) :
    (D.model r β hα (D.joinFunctional A B δ)).Endpoint t (ENNReal.ofReal (starLog G δ) *
        (2 * (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S))))) := by
  intro u
  refine le_trans ?_ (D.join_endpoint S hτ hm hn hS hL ht (t • u) α hα hd hd' A B i j)
  refine lintegral_mono fun z => le_of_eq ?_
  let p := center L z + t • u
  let W := coneWeights G D.e D.U n p ht D.cutoff D.unit
  let X := ((D.data (t,p)).reference n α (fun i => zero_lt_one.trans_le (hα i).1)).mass t p
  change ENNReal.ofReal |W.mass * potential δ
    ((D.starOperator A (D.data (t,p)) X).fromCols (D.starOperator B (D.data (t,p)) X))| = _
  unfold X
  rw [D.starOperator_data A hα ht p, D.starOperator_data B hα ht p, abs_mul, abs_of_pos W.mass_pos]

end Entangled.ContinuousGrid.WindowData
