module

public import Entangled.PlaneSquare
public import Entangled.PlanePeel
public import Entangled.PlaneRecovery

/-!
# The original row square as a finite sum

Each neighbouring variable appears once in the product. The exceptional
arm is read from the local graph without division by K. No column
coordinate is assigned to a vertex outside the chosen star.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Spectral Matrix Finset

variable {V E I : Type} [Fintype E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {r : V} (A : IncidentBlock G r I)

open Classical in
def arm (u : Parameter V) (j : I) (x y : Fin (m+2)) :=
  (D.graph u).F (A.edge j) (if G.left (A.edge j) = r then (x,y) else (y,x))

theorem arm_bounded (u : Parameter V) (j : I) (hj : A.edge j ≠ D.e) :
    D.arm A u j = A.kernel (D.weights u) D.K j := by
  funext x y
  unfold arm IncidentBlock.kernel
  split <;> simp only [ShiftWeights.boundedAt, ite_eq_right hj, Function.swap] <;> rfl

theorem arm_raw (u : Parameter V) (j : I) (hj : A.edge j ≠ D.e) :
    D.arm A u j = A.raw D.U j := by
  funext x y
  simp only [arm, graph, ShiftWeights.toLocal, ShiftWeights.F,
    Atom.change_other _ _ _ _ _ _ hj, IncidentBlock.raw]
  split <;> rfl

variable [Fintype I] [DecidableEq I]

def starSquare (u : Parameter V) :=
  rowSum ((D.graph u).μ r) ((D.graph u).σ r)
    (fun j => (D.graph u).μ (A.other j)) (D.arm A u)

theorem peel_energy {X : Type} [Fintype X] [DecidableEq X] (i : I)
    (μ d : X → ℝ) (ν : I → X → ℝ) (F : I → X → X → ℝ)
    (hm : ∀ x, 0 ≤ μ x) (hn : ∀ j x, 0 ≤ ν j x) :
    rowSum μ d ν F = energy ((massBlock μ (fun _ : Unit => ν i) (fun _ => F i))ᵀ *
      diagonal d * massBlock μ (fun j : {k // k ≠ i} => ν j.val) (fun j => F j.val)) := by
  rw [rowSum_peel _ _ _ _ i, arm_relabel]
  exact (arm_square hm (hn i) (fun j : {k // k ≠ i} => hn j.val) d (F i) (fun j => F j.val)).symm

omit [Fintype I] [DecidableEq I] in
theorem op_single (i : I) (u : Parameter V) :
    (A.single i).op (D.weights u) (fun _ => 2) D.K =
      massBlock ((D.graph u).μ r) (fun _ : Unit => (D.graph u).μ (A.other i))
        (fun _ => A.kernel (D.weights u) D.K i) := by
  rw [IncidentBlock.op, ShiftWeights.massAt_two]
  rfl

theorem op_rest (i : I) (u : Parameter V) :
    (A.rest i).op (D.weights u) (fun _ => 2) D.K =
      massBlock ((D.graph u).μ r) (fun j : {k // k ≠ i} => (D.graph u).μ (A.other j.val))
        (fun j => A.kernel (D.weights u) D.K j.val) := by
  rw [IncidentBlock.op, ShiftWeights.massAt_two]
  rfl

theorem starSquare_bounded (i : I) (ho : ∀ j, A.edge j ≠ D.e) (u : Parameter V) :
    D.starSquare A u =
      energy (((A.single i).op (D.weights u) (fun _ => 2) D.K)ᵀ *
        diagonal ((D.graph u).σ r) * (A.rest i).op (D.weights u) (fun _ => 2) D.K) := by
  let W := D.weights u
  have hm := W.nonneg (positiveScale_pos u.1)
  have he : D.arm A u = A.kernel W D.K := funext fun j => D.arm_bounded A u j (ho j)
  rw [starSquare, he, D.op_single A i u, D.op_rest A i u]
  exact peel_energy i _ _ _ _ (hm r) (fun j => hm (A.other j))

variable (rev : Bool) (C : IncidentBlock G (D.pathRow rev) I)

theorem starSquare_exceptional (i : I) (hi : C.edge i = D.e) (u : Parameter V) :
    D.starSquare C u = D.exceptionalSquare rev (C.rest i) u := by
  let W := D.weights u
  have hm := W.nonneg (positiveScale_pos u.1)
  have hn : C.other i = (if rev then G.left D.e else G.right D.e) := by
    unfold IncidentBlock.other
    rw [hi]
    cases rev <;> simp [pathRow, G.distinct D.e]
  have hf : D.arm C u i = W.pathOriented rev := by
    funext x y
    rw [arm, hi]
    cases rev <;> simp [pathRow, ShiftWeights.pathOriented, G.distinct D.e] <;> rfl
  have ho (j : {k : I // k ≠ i}) : D.arm C u j.val = (C.rest i).kernel W D.K j :=
    D.arm_bounded C u j.val (fun h => j.property (C.edge.injective (h.trans hi.symm)))
  rw [starSquare, rowSum_peel _ _ _ _ i, hn, hf]
  simp_rw [ho]
  exact (arm_square (hm (D.pathRow rev)) (hm (if rev then G.left D.e else G.right D.e))
    (fun j => hm ((C.rest i).other j)) ((D.graph u).σ (D.pathRow rev)) (W.pathOriented rev)
    ((C.rest i).kernel W D.K)).symm

end Entangled.ContinuousGrid.WindowData
