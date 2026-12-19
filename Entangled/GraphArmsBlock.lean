module

public import Entangled.GraphArmsCost
public import Entangled.MoveEdgeCurve

/-!
# Grouping the incident edges for a full triangle Hessian

The distinguished coordinate of an option type is a triangle side.
The other coordinates are precisely the exterior edges assigned to
this side. Distinct edges have distinct neighbouring vertices.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Arms
open Finset Atom.Triangle

variable {V E : Type} [DecidableEq V] [Fintype E] {G : Graph V E} {r s t : V}

abbrev Bunch (G : Graph V E) (r s t : V) (P : E → Prop) :=
  {e : E // (touch G r e ∧ ¬ touch G s e ∧ ¬ touch G t e) ∧ P e}

omit [DecidableEq V] in
theorem chosen_touch (h : Joined G r s) : touch G r h.choose ∧ touch G s h.choose := by
  have hh := h.choose_spec
  constructor
  · have hm : r ∈ ({G.left h.choose, G.right h.choose} : Set V) := hh ▸ Set.mem_insert r _
    simpa [touch, eq_comm] using hm
  · have hm : s ∈ ({G.left h.choose, G.right h.choose} : Set V) := hh ▸ Set.mem_insert_of_mem _ rfl
    simpa [touch, eq_comm] using hm

variable {P : E → Prop}

def group (G : Graph V E) (r s t : V) (P : E → Prop) :
    IncidentBlock G r (Bunch G r s t P) where
  edge := Function.Embedding.subtype _
  incident j := j.property.1.1

def other (j : Bunch G r s t P) := (group G r s t P).other j

omit [DecidableEq V] in
theorem other_injective (G : Graph V E) (r s t : V) (P : E → Prop) :
    Function.Injective (fun j : Bunch G r s t P => other j) :=
  (group G r s t P).other_injective

omit [DecidableEq V] in
theorem other_touch (j : Bunch G r s t P) : touch G (other j) j.val := by
  rw [other, IncidentBlock.other]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [DecidableEq V] in
theorem other_ne (j : Bunch G r s t P) : other j ≠ r ∧ other j ≠ s ∧ other j ≠ t := by
  refine ⟨(group G r s t P).other_ne_row j, ?_, ?_⟩
  · exact fun h => j.property.1.2.1 (Eq.mp (congrArg (fun i => touch G i j.val) h) (other_touch j))
  · exact fun h => j.property.1.2.2 (Eq.mp (congrArg (fun i => touch G i j.val) h) (other_touch j))

def block (h : Joined G r s) (t : V) (P : E → Prop) :
    IncidentBlock G r (Option (Bunch G r s t P)) where
  edge := ⟨fun j => j.elim h.choose Subtype.val, by
    rintro (_|i) (_|j) he
    · rfl
    · exact (j.property.1.2.1 ((show h.choose = j.val from he) ▸ (chosen_touch h).2)).elim
    · exact (i.property.1.2.1 ((show h.choose = i.val from he.symm) ▸ (chosen_touch h).2)).elim
    · exact congrArg some (Subtype.ext he)⟩
  incident j := by
    cases j with
    | none => exact (chosen_touch h).1
    | some j => exact j.property.1.1

omit [DecidableEq V] in
theorem other_none (hrs : r ≠ s) (h : Joined G r s) (t : V) (P : E → Prop) :
    (block h t P).other none = s := by
  rw [IncidentBlock.other, show (block h t P).edge none = h.choose from rfl]
  rcases ends G hrs h.choose (chosen_touch h).1 (chosen_touch h).2 with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · simp [hl,hr]
  · simp [hl,hrs.symm]

omit [DecidableEq V] in
theorem other_some (h : Joined G r s) (t : V) (P : E → Prop) (j : Bunch G r s t P) :
    (block h t P).other (some j) = other j := rfl

def onRight (G : Graph V E) (r v : V) (e : E) := touch G v e ∧ v ≠ r
def onLeft (G : Graph V E) (r v : V) (e : E) := ¬ onRight G r v e

instance (G : Graph V E) (r v : V) : DecidablePred (onRight G r v) := by
  intro e; unfold onRight; infer_instance

instance (G : Graph V E) (r v : V) : DecidablePred (onLeft G r v) := by
  intro e; unfold onLeft; infer_instance

omit [DecidableEq V] in
theorem disjoint (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (h₁ : Joined G r s) (h₂ : Joined G r t) (v : V)
    (i : Option (Bunch G r s t (onLeft G r v))) (j : Option (Bunch G r t s (onRight G r v))) :
    (block h₁ t (onLeft G r v)).other i ≠ (block h₂ s (onRight G r v)).other j := by
  rintro h
  rcases i with _|i <;> rcases j with _|j
  · rw [other_none hrs, other_none hrt] at h
    exact hst h
  · rw [other_none hrs, other_some] at h
    exact (other_ne j).2.2 h.symm
  · rw [other_none hrt, other_some] at h
    exact (other_ne i).2.2 h
  · rw [other_some, other_some] at h
    have e : i.val = j.val := unique_side G (other_ne i).1.symm i.val j.val
      i.property.1.1 (other_touch i) j.property.1.1 (h.symm ▸ other_touch j)
    exact i.property.2 (e.symm ▸ j.property.2)

end Entangled.ContinuousGrid.Arms
