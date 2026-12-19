module

public import Entangled.GraphMainSingle
public import Entangled.GraphArmsOutside
public import Entangled.GraphInc

/-!
# Row Gram comparison in the first high-mode cost

At the second vertex of the triangle the first group consists of its
edge to the first vertex. The second group contains all other incident
edges. The probability coordinate corresponding to the first vertex
can be summed away before applying the marginal bound.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Finset Matrix Spectral Atom.Triangle Arms

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
    {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r s t : V} {δ : ℝ} (u : Parameter V) (he : touch G r D.e) (hnse : ¬ touch G s D.e)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hj : Joined G s t) (A : IncidentBlock G s Unit) (ha : A.other () = r)

omit [Fintype V] [DecidableEq V] in
include hrt hst ha in
theorem main_disjoint (k : Unit) (j : Option (Bunch G s t r (fun _ => True))) :
    A.other k ≠ (Arms.block hj r (fun _ => True)).other j := by
  cases k
  rw [ha]
  cases j with
  | none => rw [other_none hst]; exact hrt
  | some j => exact (other_ne j).2.2.symm

variable [DecidableEq E]

include hst in
theorem gram_main_attached :
    gramOrder (cap V (4^8))
      (Modes.attach (Modes.lifted ((D.graph u).inside he s t).mass ((D.graph u).incU r s t))
        ((D.graph u).inside he s t).J)
      ((Arms.block hj r (fun _ => True)).op (D.weights u) (fun _ => 2) D.K) := by
  let d := D.graph u
  let m₀ := (d.inside he s t).mass
  let p (z : (V → Fin (m+2)) × Fin (m+2)) := Function.update z.1 r z.2
  have hp := d.inside_marginal he s t (fun j : Bunch G s t r (fun _ => True) => other j)
    (other_injective G s t r (fun _ => True)) other_ne
  have h := D.gram_outside u hst hj r d.normal (fun _ _ _ _ => rfl)
    m₀ (d.inside he s t).mass_nonneg p hp
  have hu : Modes.lifted m₀ (d.incU r s t) =
      fun z x => Real.sqrt (m₀ z) * ∏ f, incident G d.normal s t r (p z) x f := by
    funext z x
    unfold Modes.lifted Atom.Triangle.Local.incU
    refine congrArg (_ * ·) (prod_congr rfl fun f _ => ?_)
    simp only [incident, and_comm, p]
  rw [hu]
  exact h

include hrs hst ha in
theorem main_point (hd : 0 < δ) :
    let d := (D.graph u).inside he s t
    let b := (D.graph u).incidence he hnse hrt
    rowHessian δ (fromCols d.F (Modes.attach (Modes.lifted d.mass b.U) d.J)) b.D ≤
      (cap V (4^8))^2 * rowHessian δ ((A.op (D.weights u) (fun _ => 2) D.K).fromCols
        ((Arms.block hj r (fun _ => True)).op (D.weights u) (fun _ => 2) D.K))
        (diagonal ((D.graph u).σ s)) := by
  intro d b
  have hu := D.gram_main_arm u hrs.symm A ha
  have hv := D.gram_main_attached u he hst hj
  exact rowHessian_gramOrder hd (one_le_pow₀ (by norm_num)) (hu.join hv) _

end Entangled.ContinuousGrid.WindowData
