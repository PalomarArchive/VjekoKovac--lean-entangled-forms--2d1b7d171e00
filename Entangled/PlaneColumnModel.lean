module

public import Entangled.PlaneColumnInactive
public import Entangled.MoveTraceWindow

/-!
# One- and two-block trace-log functionals of the positive mass arrays

The optional exceptional edge is divided by K once. The normalizer and
both weight arrays enter independently of the reweighted Gaussian masses.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Spectral Matrix

variable {V E I J : Type} [Fintype E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r : V} (A : IncidentBlock G r I) (B : IncidentBlock G r J)

def starKernel (W : WeightData V (Fin (m+2))) (j : I) (x y : Fin (m+2)) : ℝ :=
  A.raw D.U j x y * (if A.mark D.e = some j then
    W.1 / (W.2 r x * W.2 (A.other j) y) / (4 / D.τ^2) else 1)

def starOperator (W : WeightData V (Fin (m+2))) (X : V → Fin (m+2) → ℝ) :=
  massBlock (X r) (fun j => X (A.other j)) (D.starKernel A W)

def starFunctional (δ : ℝ) : Functional V m :=
  fun W X => potential δ (D.starOperator A W X)

def joinFunctional (δ : ℝ) : Functional V m :=
  fun W X => potential δ ((D.starOperator A W X).fromCols (D.starOperator B W X))

theorem starOperator_frozen {t : ℝ} (p : V → ℝ)
    (W : Weights V (Fin (m+2)) (fun l => enlargedMass n m t (p l)) D.τ)
    (s : ℝ) :
    D.starOperator A (W.M s, W.w s) = D.frozenStar A p W s := rfl

theorem starOperator_ignore (W : WeightData V (Fin (m+2))) (i : V)
    (hi : i ≠ r) (hj : ¬ Joined G r i)
    (X Y : V → Fin (m+2) → ℝ) (h : ∀ j, j ≠ i → X j = Y j) :
    D.starOperator A W X = D.starOperator A W Y := by
  have he (k : I) : A.other k ≠ i := fun hk => hj ⟨A.edge k, by rw [A.endpoints, hk]⟩
  rw [starOperator, starOperator, h r hi.symm]
  exact congrArg (fun f => massBlock _ f _) (funext fun k => h _ (he k))

end Entangled.ContinuousGrid.WindowData
