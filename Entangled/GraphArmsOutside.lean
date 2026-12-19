module

public import Entangled.GraphArmsBlock
public import Entangled.GraphMainAttach

/-!
# Removing unused variables from a group of arms

The column mass bound is applied to an arbitrary subfamily of exterior
edges. This includes the case of one triangle side and no exterior arms.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Finset Atom.Triangle Spectral Arms

variable {V E Ω : Type} [DecidableEq V] [Fintype E] {G : Graph V E} {r s : V}
    {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    (u : Parameter V) (hrs : r ≠ s) (h₁ : Joined G r s) (t : V)
    (F : E → Fin (m+2) × Fin (m+2) → ℝ)
    (hF : ∀ e, touch G r e → ∀ x y, F e (x,y) = (D.weights u).boundedAt D.K e x y)
    (Q : E → Prop)

include hF hrs in
theorem arm_side_kernel :
    (Arms.block h₁ t Q).kernel (D.weights u) D.K none = link G F r s := by
  funext x y
  rw [link_eq G F hrs h₁.choose (chosen_touch h₁).1 (chosen_touch h₁).2,
    IncidentBlock.kernel, show (Arms.block h₁ t Q).edge none = h₁.choose from rfl]
  by_cases hh : G.left h₁.choose = r
  · simp only [ite_eq_left hh, hF _ (chosen_touch h₁).1]
  · simp only [ite_eq_right hh, Function.swap, hF _ (chosen_touch h₁).1]

include hF in
theorem arm_insertion (j : Bunch G r s t Q) (x : V → Fin (m+2)) (a : Fin (m+2)) :
    incident G F r s t x a j.val =
      (group G r s t Q).kernel (D.weights u) D.K j a (x (other j)) := by
  rw [incident, ite_eq_left j.property.1, edgeVal, IncidentBlock.kernel,
    show (group G r s t Q).edge j = j.val from rfl]
  have hn := (other_ne j).1
  rcases ends G hn.symm j.val j.property.1.1 (other_touch j) with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [ite_eq_left hl, hl, hr, Function.update_self, Function.update_of_ne hn]
    exact hF j.val j.property.1.1 _ _
  · rw [ite_eq_right (show G.left j.val ≠ r from fun h => hn (hl.symm.trans h)),
      hl, hr, Function.update_self, Function.update_of_ne hn]
    exact hF j.val j.property.1.1 _ _

variable [DecidablePred Q]

include hF in
theorem arm_product (x : V → Fin (m+2)) (a : Fin (m+2)) :
    (∏ e, if Q e then incident G F r s t x a e else 1) =
      ∏ j : Bunch G r s t Q, (group G r s t Q).kernel (D.weights u) D.K j a (x (other j)) := by
  symm
  refine Fintype.prod_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro e he
    split
    · rename_i h
      exact ite_eq_right (fun h' => he ⟨⟨e,h',h⟩,rfl⟩)
    · rfl
  · intro j
    rw [ite_eq_left j.property.2, D.arm_insertion u t F hF Q]



include hrs hF in
theorem arm_op :
    (Arms.block h₁ t Q).op (D.weights u) (fun _ => 2) D.K =
      massBlock ((D.graph u).μ r)
        (fun o : Option (Bunch G r s t Q) =>
          o.elim ((D.graph u).μ s) (fun j => (D.graph u).μ (other j)))
        (fun o => o.elim (link G F r s) ((group G r s t Q).kernel (D.weights u) D.K)) := by
  rw [IncidentBlock.op, ShiftWeights.massAt_two]
  congr 1
  · funext o
    cases o with
    | none => rw [other_none hrs]; rfl
    | some j => rfl
  · funext o
    cases o with
    | none => exact D.arm_side_kernel u hrs h₁ t F hF Q
    | some j => rfl

variable [Fintype V] [DecidableEq E] [Fintype Ω]

include hrs hF in
theorem gram_group (w : Ω → ℝ) (hw : ∀ h, 0 ≤ w h) (p : Ω → V → Fin (m+2))
    (hp : ∀ f : (Bunch G r s t Q → Fin (m+2)) → ℝ, (∀ y, 0 ≤ f y) →
      (∑ h, w h * f (fun j => p h (other j))) ≤ cap V (4^8) *
        ∑ y, (∏ i, (D.graph u).μ (other i) (y i)) * f y) :
    gramOrder (cap V (4^8))
      (Modes.attach (fun h x => Real.sqrt (w h) * ∏ e,
        if Q e then incident G F r s t (p h) x e else 1) (mat G (D.graph u).μ F r s))
      ((Arms.block h₁ t Q).op (D.weights u) (fun _ => 2) D.K) := by
  rw [D.arm_op u hrs h₁ t F hF Q]
  simp_rw [D.arm_product u t F hF Q]
  exact gram_attach ((D.graph u).μ r) ((D.graph u).μ s) (fun j => (D.graph u).μ (other j))
    (link G F r s) ((group G r s t Q).kernel (D.weights u) D.K)
    (fun j => (D.graph u).nonneg (other j)) w hw (fun h j => p h (other j)) _ hp

include hrs hF in
theorem gram_outside (w : Ω → ℝ) (hw : ∀ h, 0 ≤ w h) (p : Ω → V → Fin (m+2))
    (hp : ∀ f : (Bunch G r s t (fun _ => True) → Fin (m+2)) → ℝ, (∀ y, 0 ≤ f y) →
      (∑ h, w h * f (fun j => p h (other j))) ≤ cap V (4^8) *
        ∑ y, (∏ i, (D.graph u).μ (other i) (y i)) * f y) :
    gramOrder (cap V (4^8))
      (Modes.attach (fun h x => Real.sqrt (w h) * ∏ e, incident G F r s t (p h) x e)
        (mat G (D.graph u).μ F r s))
      ((Arms.block h₁ t (fun _ => True)).op (D.weights u) (fun _ => 2) D.K) := by
  simpa only [ite_true] using D.gram_group u hrs h₁ t F hF (fun _ => True) w hw p hp

end Entangled.ContinuousGrid.WindowData
