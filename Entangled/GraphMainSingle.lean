module

public import Entangled.GraphMainMass
public import Entangled.GraphGram
public import Entangled.MoveEdgeCurve

/-!
# The first arm at the unmarked triangle vertex

A one-edge block differs from the original matrix only by the indexing
of its columns by functions on a one-point space. The second arm will
carry all the exterior variables.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Finset Matrix Spectral Atom.Triangle

variable {V E : Type} [Fintype E] {G : Graph V E} {s r t : V} {L : Forms V}
    {P : Set V} {n m : ℕ}

theorem main_arm_exists (hsr : s ≠ r) (hj : Joined G s r) :
    ∃ A : IncidentBlock G s Unit, A.other () = r := by
  obtain ⟨e,he⟩ := hj
  have hs : touch G s e := by
    have hu : s ∈ ({G.left e, G.right e} : Set V) := by rw [← he]; simp
    simpa [touch, eq_comm] using hu
  have hr : touch G r e := by
    have hu : r ∈ ({G.left e, G.right e} : Set V) := by rw [← he]; simp
    simpa [touch, eq_comm] using hu
  let A : IncidentBlock G s Unit := ⟨⟨fun _ => e, fun _ _ _ => Subsingleton.elim _ _⟩, fun _ => hs⟩
  refine ⟨A, ?_⟩
  classical
  rw [IncidentBlock.other, show A.edge () = e from rfl]
  rcases ends G hsr e hs hr with ⟨hl,hr'⟩|⟨hl,hr'⟩
  · simp [hl, hr']
  · simp [hl, hsr.symm]

namespace WindowData

variable [DecidableEq V] (D : WindowData G P L n m)

theorem main_arm_kernel (u : Parameter V) (hsr : s ≠ r) (A : IncidentBlock G s Unit)
    (ha : A.other () = r) :
    link G (D.graph u).normal s r = A.kernel (D.weights u) D.K () := by
  have ht : touch G r (A.edge ()) := by
    rw [← ha, IncidentBlock.other]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  funext x y
  rw [link_eq G _ hsr (A.edge ()) (A.incident ()) ht]
  by_cases h : G.left (A.edge ()) = s
  · rw [ite_eq_left h, IncidentBlock.kernel, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, IncidentBlock.kernel, ite_eq_right h]
    rfl

variable [Fintype V]

theorem gram_main_arm (u : Parameter V) (hsr : s ≠ r) (A : IncidentBlock G s Unit)
    (ha : A.other () = r) :
    gramOrder (cap V (4^8)) (mat G (D.graph u).μ (D.graph u).normal s r)
      (A.op (D.weights u) (fun _ => 2) D.K) := by
  have hc : 1 ≤ cap V ((4:ℝ)^8) := one_le_pow₀ (by norm_num)
  rw [IncidentBlock.op, ShiftWeights.massAt_two, mat, D.main_arm_kernel u hsr A ha]
  intro z
  refine le_trans (b := ∑ j : Unit → Fin (m+2),
    (z ᵥ* massBlock ((D.weights u).μ s) (fun j => (D.weights u).μ (A.other j))
      (A.kernel (D.weights u) D.K)) j ^ 2) ?_
    (le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) hc)
  apply le_of_eq
  symm
  refine Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun k => ?_
  simp only [vecMul, dotProduct, massBlock, Fintype.prod_unique, Atom.matrixOf, Matrix.of_apply,
    show (default : Unit) = () from rfl, ha]
  rfl

end WindowData
end Entangled.ContinuousGrid
