module

public import Entangled.PlaneResolvent
public import Entangled.PlaneRowOriginal
public import Entangled.PlaneRowAssign

/-!
# Ordinary arms of a star containing the distinguished edge

Build the rare star on its set of neighbouring vertices from a family
of incident edges. The enumeration may change the column space. Its
Gram matrix is unchanged, so the two functionals agree on every mass
array, including at the switched row variance.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Motion Transport MeasureTheory Finset Filter Matrix Spectral

namespace IncidentBlock
variable {V E I : Type} [Fintype E] {G : Graph V E} {r : V}

variable [Fintype I] [DecidableEq V] (A : IncidentBlock G r I)

def arms : I ≃ ↥(univ.image A.other) :=
  Equiv.ofBijective (fun i => ⟨A.other i, mem_image_of_mem _ (mem_univ i)⟩)
    ⟨fun i j h => A.other_injective (congrArg Subtype.val h), by
      intro v
      obtain ⟨i,_,hi⟩ := mem_image.mp v.property
      exact ⟨i,Subtype.ext hi⟩⟩

end IncidentBlock

namespace WindowData

variable {V E I : Type} [Fintype I] [Fintype E] [DecidableEq V]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) (rev : Bool)
    (F : IncidentBlock G (D.pathRow rev) I) (ho : F.mark D.e = none)

def asRare : RareStar V (Fin (m+2)) where
  r := D.pathRow rev
  a := if rev then G.left D.e else G.right D.e
  s := univ.image F.other
  ha := ShiftWeights.path_ne G D.e rev
  ar := by
    intro hx
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    have hr : D.pathRow rev = G.left D.e ∨ D.pathRow rev = G.right D.e := by
      cases rev <;> simp [pathRow]
    have hn := F.ordinary_vertices D.e hr ho i
    split at hi
    · exact hn.1 hi
    · exact hn.2 hi
  rr := by
    intro hx
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact F.other_ne_row i hi
  U x y := (shiftInput D.U D.e (if rev then (y,x) else (x,y))).re
  F i := if h : i ∈ univ.image F.other then F.raw D.U (F.arms.symm ⟨i,h⟩)
         else fun _ _ => 0

theorem asRare_fits : (D.asRare rev F ho).Fits D rev := by
  refine ⟨rfl,rfl,fun _ _ => rfl,?_⟩
  intro i hi
  obtain ⟨j,_,hj⟩ := mem_image.mp (show i ∈ univ.image F.other from hi)
  subst i
  exact ⟨F.edge j, (F.endpoints j).symm⟩

theorem asRare_raw (i : I) : (D.asRare rev F ho).F (F.other i) = F.raw D.U i := by
  have he : F.other i ∈ univ.image F.other := mem_image_of_mem _ (mem_univ i)
  simp only [asRare, dite_eq_left he]
  exact congrArg (F.raw D.U) (F.arms.symm_apply_apply i)

theorem asRare_ordinary :
    ∀ i ∈ (D.asRare rev F ho).s, ∃ U : IncidentBlock G (D.asRare rev F ho).r Unit,
      U.other () = i ∧ (D.asRare rev F ho).F i = U.raw D.U () := by
  intro i hi
  obtain ⟨j,_,hj⟩ := mem_image.mp (show i ∈ univ.image F.other from hi)
  subst i
  exact ⟨F.single j, rfl, D.asRare_raw rev F ho j⟩

variable [DecidableEq I]

theorem asRare_gram (X : V → Fin (m+2) → ℝ) (u : Parameter V) :
    let A := D.asRare rev F ho
    let B := F.heatOp (D.weights u) D.K X
    A.C X * (A.C X)ᵀ = B * Bᵀ := by
  intro A B
  let e : I ≃ ↥A.s := F.arms
  let g : (↥A.s → Fin (m+2)) ≃ (I → Fin (m+2)) := Equiv.arrowCongr e.symm (Equiv.refl _)
  have hk (j : I) : F.kernel (D.weights u) D.K j = A.F (e j) := by
    rw [weights, ← D.starKernel_data F (positiveScale_pos u.1) (center L u.2.2 + u.2.1)]
    change _ = (D.asRare rev F ho).F (F.other j)
    rw [D.asRare_raw rev F ho j]
    funext x y
    simp [starKernel, ho]
  have he (x : Fin (m+2)) (y : ↥A.s → Fin (m+2)) : A.C X x y = B x (g y) := by
    simp only [B, IncidentBlock.heatOp, RareStar.C, massBlock, Matrix.of_apply, hk]
    rw [← Equiv.prod_comp e (fun j => A.F j x (y j)),
      ← Equiv.prod_comp e (fun j => Real.sqrt (X j.val (y j)))]
    rfl
  ext x y
  simp only [Matrix.mul_apply, transpose_apply]
  exact Fintype.sum_equiv g _ _ (fun j => by rw [he, he])

theorem asRare_functional (l : ℝ) (u : Parameter V) :
    (D.asRare rev F ho).functional l (D.data (basePoint L u)) =
      fun X => rarePotential l ((D.weights u).pathOp rev X) (F.heatOp (D.weights u) D.K X) := by
  let A := D.asRare rev F ho
  funext X
  have he : (A.reweight (D.data (basePoint L u))).S X = (D.weights u).pathOp rev X :=
    A.S_path D (D.asRare_fits rev F ho) (positiveScale_pos u.1)
      (center L u.2.2 + u.2.1) X
  change rarePotential l ((A.reweight (D.data (basePoint L u))).S X) (A.C X) = _
  rw [he, rarePotential, rarePotential]
  exact congrArg (fun M => hsDot M _) (D.asRare_gram rev F ho X u)

end WindowData
end Entangled.ContinuousGrid
