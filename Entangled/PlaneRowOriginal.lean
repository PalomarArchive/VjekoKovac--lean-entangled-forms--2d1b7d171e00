module

public import Entangled.PlaneRowSingle

/-!
# Identifying the auxiliary Hessian and full-star row bounds

The auxiliary edge uses the exact same masses, variances, orientation
and distinguished-edge normalization as the whole star, before the
final row variance switch.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Spectral Matrix Transport Column
open scoped ENNReal

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β M δ : ℝ} {r : V} {α : V → ℝ}
    (A : IncidentBlock G r Unit) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)

/-- The single-edge Hessian in the actual normalized cell basis. -/
def columnCost (α : V → ℝ) (δ : ℝ) (u : Parameter V) : ℝ :=
  let W := D.weights u
  let i := A.other ()
  let F := Atom.matrixOf (W.massAt α r) (W.massAt α i) (A.kernel W D.K ())
  let z := fun x => cellDirection (cellMeasure n m x) (α i) (positiveScale u.1)
    ((center L u.2.2 + u.2.1) i)
  gramHessian δ F (corr F z)

theorem columnCost_eq (β : ℝ) (hn : 0 < n) (hd : 0 < δ) (u : Parameter V) :
    D.originalQ r hα (D.starFunctional A δ) β u (A.other ()) (A.other ()) =
      D.columnCost A α δ u := by
  let t := positiveScale u.1
  let p := center L u.2.2 + u.2.1
  let i := A.other ()
  let R := (D.data (t,p)).reference n α (fun j => zero_lt_one.trans_le (hα j).1)
  have ht := positiveScale_pos u.1
  have hp : ∀ j x, 0 < R.mass t p j x :=
    D.model_mass_pos r β hα (D.starFunctional A δ) hn ht p
  have hm : R.mass t p = (D.weights u).massAt α := D.data_mass hα ht p
  have hk : D.starKernel A (D.data (t,p)) = A.kernel (D.weights u) D.K :=
    D.starKernel_data A ht p
  change R.Q (D.starFunctional A δ (D.data (t,p))) t p i i = _
  rw [D.single_functional A, hk]
  have h := (R.trace_edge ht hp (A.other_ne_row ()) (A.kernel (D.weights u) D.K ())).A_Q_column
    hd i (A.other_ne_row ())
  have hh := h.2
  rw [hm] at hh
  simp only [i, ite_true] at hh
  exact hh

/-- Single-edge heat estimate converted to the auxiliary term for
the column comparison in exactly the original graph law. -/
theorem auxiliary_column (hn : 0 < n) (ha : 0 < a) (hβ : 0 < β) (hd : 0 < δ)
    (h : let T := D.model r β hα (D.starFunctional A δ)
         Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ M) :
    Diagonal (D.law a b β) (D.columnCost A α δ) (2*M) := by
  have hq := D.single_edge_diagonal A hα hn ha hβ hd h (A.other ())
  simp_rw [D.columnCost_eq A hα β hn hd] at hq
  exact hq

variable (F : IncidentBlock G r I) (C : IncidentBlock G r J)

omit [Fintype V] in
theorem starOperator_original (u : Parameter V) :
    D.starOperator F (D.data (basePoint L u)) = F.heatOp (D.weights u) D.K := by
  have he : D.starKernel F (D.data (basePoint L u)) = F.kernel (D.weights u) D.K :=
    D.starKernel_data F (positiveScale_pos u.1) _
  funext X
  rw [starOperator, he]
  rfl

theorem star_row_scaled (hn : 0 < n) (ha : 0 < a) (hβ : 0 < β) (hr : r ∈ P) (hd : 0 < δ)
    (h : let T := D.model r β (rowVariance_mem r) (D.starFunctional F δ)
         Diagonal (scaledBase V a b) (fun x => T.weightedQ x r r) M) :
    (∫⁻ u, ENNReal.ofReal (rowHessian δ (F.op (D.weights u) (fun _ => 2) D.K)
      (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤ ENNReal.ofReal M := by
  have hq := D.switched_diagonal r (D.starFunctional F δ) ha hβ h
  have he : (fun u => D.starFunctional F δ (D.data (basePoint L u))) =
      fun u X => potential δ (F.heatOp (D.weights u) D.K X) := by
    funext u X
    rw [starFunctional, D.starOperator_original]
  rw [he] at hq
  exact D.star_row hn hr hd F hq

theorem join_row_scaled (hn : 0 < n) (ha : 0 < a) (hβ : 0 < β) (hr : r ∈ P) (hd : 0 < δ)
    (h : let T := D.model r β (rowVariance_mem r) (D.joinFunctional F C δ)
         Diagonal (scaledBase V a b) (fun x => T.weightedQ x r r) M) :
    (∫⁻ u, ENNReal.ofReal (rowHessian δ ((F.op (D.weights u) (fun _ => 2) D.K).fromCols
      (C.op (D.weights u) (fun _ => 2) D.K)) (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤
      ENNReal.ofReal M := by
  have hq := D.switched_diagonal r (D.joinFunctional F C δ) ha hβ h
  have he : (fun u => D.joinFunctional F C δ (D.data (basePoint L u))) =
      fun u X => potential δ ((F.heatOp (D.weights u) D.K X).fromCols
        (C.heatOp (D.weights u) D.K X)) := by
    funext u X
    rw [joinFunctional, D.starOperator_original, D.starOperator_original]
  rw [he] at hq
  exact D.join_row hn hr hd F C hq

end Entangled.ContinuousGrid.WindowData
