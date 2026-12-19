module

public import Entangled.PlaneRowOriginal
public import Entangled.PlaneColumnWord

/-!
# Single-edge charges indexed by the neighbouring vertex

Graph simplicity makes the oriented cell table independent of the
choice of arm. Vertices outside the neighbourhood have zero charge.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Spectral Matrix Transport Column

variable {V E I : Type} [Fintype E] {G : Graph V E} {r : V}

/-- One arm with the original edge orientation. -/
def IncidentBlock.single (F : IncidentBlock G r I) (j : I) : IncidentBlock G r Unit where
  edge := ⟨fun _ => F.edge j, fun _ _ _ => Subsingleton.elim _ _⟩
  incident _ := F.incident j

namespace WindowData

variable {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m) (r : V)
    {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) {a b β A δ : ℝ}

open Classical in
def assignedKernel (u : Parameter V) (i : V) : Fin (m+2) → Fin (m+2) → ℝ :=
  if h : ∃ U : IncidentBlock G r Unit, U.other () = i then
    h.choose.kernel (D.weights u) D.K () else 0

theorem assignedKernel_eq (u : Parameter V) (F : IncidentBlock G r I) (j : I) :
    D.assignedKernel r u (F.other j) = F.kernel (D.weights u) D.K j := by
  have h : ∃ U : IncidentBlock G r Unit, U.other () = F.other j := ⟨F.single j, rfl⟩
  have he : h.choose.edge () = F.edge j :=
    G.simple ((h.choose.endpoints ()).trans
      ((congrArg (fun v => ({r,v} : Set V)) h.choose_spec).trans (F.endpoints j).symm))
  rw [assignedKernel, dite_eq_left h]
  classical
  exact congrArg (fun e => if G.left e = r then (D.weights u).boundedAt D.K e
    else Function.swap ((D.weights u).boundedAt D.K e)) he

theorem assignedKernel_bound (u : Parameter V) (i : V) (x y : Fin (m+2)) :
    |D.assignedKernel r u i x y| ≤ 1 := by
  unfold assignedKernel
  split
  · exact IncidentBlock.kernel_bound _ _ (le_refl D.K) D.unit _ _ _
  simp

def assignedMatrices (α : V → ℝ) (u : Parameter V) (i : V) :=
  let X := (D.weights u).massAt α
  Atom.matrixOf (X r) (X i) (D.assignedKernel r u i)

variable [DecidableEq V]

def assignedCost (δ : ℝ) (i : V) (u : Parameter V) :=
  let R := (D.data (basePoint L u)).reference n α (fun j => zero_lt_one.trans_le (hα j).1)
  edgeHessian δ (D.assignedMatrices r α u) (R.Z (basePoint L u).1 (basePoint L u).2) i

theorem assignedCost_eq (U : IncidentBlock G r Unit) (δ : ℝ) (u : Parameter V) :
    D.assignedCost r hα δ (U.other ()) u = D.columnCost U α δ u := by
  simp only [assignedCost, edgeHessian, assignedMatrices, D.assignedKernel_eq]
  rfl

variable [Fintype V]

theorem assignedCost_bound (hA : 0 ≤ A)
    (haux : ∀ U : IncidentBlock G r Unit, Diagonal (D.law a b β) (D.columnCost U α δ) A)
    (i : V) : Diagonal (D.law a b β) (D.assignedCost r hα δ i) A := by
  by_cases h : ∃ U : IncidentBlock G r Unit, U.other () = i
  · obtain ⟨U,rfl⟩ := h
    rw [show D.assignedCost r hα δ (U.other ()) = D.columnCost U α δ from
      funext (D.assignedCost_eq r hα U δ)]
    exact haux U
  have he (u : Parameter V) : D.assignedMatrices r α u i = 0 := by
    ext x y
    simp [assignedMatrices, assignedKernel, h, Atom.matrixOf]
  have hz : D.assignedCost r hα δ i = fun _ => 0 := by
    funext u
    simp only [assignedCost, edgeHessian, he, corr, Matrix.zero_mul]
    simpa using hessian_smul δ 0 (0 : Matrix (Fin (m+2)) (Fin (m+2)) ℝ) 0
  rw [hz]
  exact ⟨ae_of_all _ fun _ => le_rfl, integrable_zero _ _ _, by simpa using hA⟩

end WindowData
end Entangled.ContinuousGrid
