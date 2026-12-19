module

public import Entangled.PlaneRowMixed

/-!
# Integrated trace-log tests of §6.2

The signed heat inequalities for the full stars and their single arms
give the row test at the original graph masses, with no row or mixed
derivative assumptions. Two blocks have disjoint column labels.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Spectral Matrix Transport Column
open scoped ENNReal

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β A M δ : ℝ} {r : V} {α : V → ℝ}
    (F : IncidentBlock G r I) (C : IncidentBlock G r J)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
include F in
private theorem aux_nonneg
    (haux : ∀ U : IncidentBlock G r Unit, Diagonal (D.law a b β) (D.columnCost U α δ) A) :
    0 ≤ A := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hh := haux (F.single i)
  exact (integral_nonneg_of_ae hh.nonneg).trans hh.bound

theorem star_diagonal_bound (ha : 0 < a) (hβ : 0 < β) (hn : 0 < n) (hd : 0 < δ)
    (hd' : δ ≤ 1/2)
    (hq : let T := D.model r β hα (D.starFunctional F δ)
          Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ M)
    (haux : ∀ U : IncidentBlock G r Unit, Diagonal (D.law a b β) (D.columnCost U α δ) A) :
    Diagonal (D.law a b β) (fun u => D.originalQ r hα (D.starFunctional F δ) β u r r)
      (logRowBound L r β M (mixedCoeff G δ) A) :=
  D.absorb_log ha hβ (D.admissible_star F β hα hn hd) hq _
    (D.assignedCost_bound r hα (D.aux_nonneg F haux) haux) (mixedCoeff_nonneg G hd hd')
    (D.star_mixed F hα β hn hd hd')

theorem join_diagonal_bound (hdisj : ∀ i j, F.other i ≠ C.other j)
    (ha : 0 < a) (hβ : 0 < β) (hn : 0 < n) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hq : let T := D.model r β hα (D.joinFunctional F C δ)
          Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ M)
    (haux : ∀ U : IncidentBlock G r Unit, Diagonal (D.law a b β) (D.columnCost U α δ) A) :
    Diagonal (D.law a b β) (fun u => D.originalQ r hα (D.joinFunctional F C δ) β u r r)
      (logRowBound L r β M (mixedCoeff G δ) A) :=
  D.absorb_log ha hβ (D.admissible_join F C β hα hn hd) hq _
    (D.assignedCost_bound r hα (D.aux_nonneg F haux) haux) (mixedCoeff_nonneg G hd hd')
    (D.join_mixed F C hα hdisj β hn hd hd')

theorem star_row_budget (ha : 0 < a) (hβ : 0 < β) (hn : 0 < n) (hr : r ∈ P)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hq : let T := D.model r β (rowVariance_mem r) (D.starFunctional F δ)
          Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ M)
    (haux : ∀ U : IncidentBlock G r Unit,
      Diagonal (D.law a b β) (D.columnCost U (rowVariance r) δ) A) :
    (∫⁻ u, ENNReal.ofReal (rowHessian δ (F.op (D.weights u) (fun _ => 2) D.K)
      (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤
      ENNReal.ofReal (logRowBound L r β M (mixedCoeff G δ) A) := by
  have hh := D.star_diagonal_bound F (rowVariance_mem r) ha hβ hn hd hd' hq haux
  simp_rw [D.originalQ_switch] at hh
  have he : (fun u => D.starFunctional F δ (D.data (basePoint L u))) =
      fun u X => potential δ (F.heatOp (D.weights u) D.K X) := by
    funext u X
    rw [starFunctional, D.starOperator_original]
  rw [he] at hh
  exact D.star_row hn hr hd F hh

theorem join_row_budget (hdisj : ∀ i j, F.other i ≠ C.other j)
    (ha : 0 < a) (hβ : 0 < β) (hn : 0 < n) (hr : r ∈ P) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hq : let T := D.model r β (rowVariance_mem r) (D.joinFunctional F C δ)
          Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ M)
    (haux : ∀ U : IncidentBlock G r Unit,
      Diagonal (D.law a b β) (D.columnCost U (rowVariance r) δ) A) :
    (∫⁻ u, ENNReal.ofReal (rowHessian δ ((F.op (D.weights u) (fun _ => 2) D.K).fromCols
      (C.op (D.weights u) (fun _ => 2) D.K)) (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤
      ENNReal.ofReal (logRowBound L r β M (mixedCoeff G δ) A) := by
  have hh := D.join_diagonal_bound F C (rowVariance_mem r) hdisj ha hβ hn hd hd' hq haux
  simp_rw [D.originalQ_switch] at hh
  have he : (fun u => D.joinFunctional F C δ (D.data (basePoint L u))) =
      fun u X => potential δ ((F.heatOp (D.weights u) D.K X).fromCols
        (C.heatOp (D.weights u) D.K X)) := by
    funext u X
    rw [joinFunctional, D.starOperator_original, D.starOperator_original]
  rw [he] at hh
  exact D.join_row hn hr hd F C hh

end Entangled.ContinuousGrid.WindowData
