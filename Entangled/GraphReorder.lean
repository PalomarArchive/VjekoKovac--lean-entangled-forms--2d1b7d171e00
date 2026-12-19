module

public import Entangled.AtomTriangleExterior

/-!
# Labelling a selected triangle

An edge outside the triangle keeps the original labelling. Otherwise
choose its first incident vertex as a and a vertex off that edge as b.
The third vertex c may be on or off the distinguished edge.
-/

@[expose] public section
namespace Entangled

variable {V E : Type} [Fintype E] {G : Graph V E} {r s t : V}

theorem Joined.flip (h : Joined G r s) : Joined G s r := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,(Set.pair_comm s r).trans he⟩

namespace Atom.Triangle

theorem reorder (G : Graph V E) (P : Set V) (e : E)
    (hr : r ∈ P) (hs : s ∈ P) (ht : t ∈ P)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hj : Joined G r s) (hk : Joined G r t) (hl : Joined G s t) :
    Apart G e r s t ∨
    ∃ a b c, a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Joined G a b ∧ Joined G a c ∧ Joined G b c ∧ touch G a e ∧ ¬ touch G b e := by
  by_cases hu : touch G r e
  · by_cases hv : touch G s e
    · have hw : ¬ touch G t e := by
        rcases ends G hrs e hu hv with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [touch,h₁,h₂,hrt,hst]
      exact .inr ⟨r,t,s,hr,ht,hs,hrt,hrs,hst.symm,hk,hj,hl.flip,hu,hw⟩
    exact .inr ⟨r,s,t,hr,hs,ht,hrs,hrt,hst,hj,hk,hl,hu,hv⟩
  by_cases hv : touch G s e
  · exact .inr ⟨s,r,t,hs,hr,ht,hrs.symm,hst,hrt,hj.flip,hl,hk,hv,hu⟩
  by_cases hw : touch G t e
  · exact .inr ⟨t,r,s,ht,hr,hs,hrt.symm,hst.symm,hrs,hk.flip,hl.flip,hj,hw,hu⟩
  exact .inl ⟨hu,hv,hw⟩

end Atom.Triangle
end Entangled
