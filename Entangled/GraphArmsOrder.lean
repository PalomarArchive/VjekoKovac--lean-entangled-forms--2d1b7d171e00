module

public import Entangled.GraphArmsMarginal
public import Entangled.GraphArmsOutside
public import Entangled.GraphGram

/-!
# Comparing triangle charges with the two-block vertex test

The first block includes the exterior edges other than the edge
towards the displaced coordinate. The second includes that edge,
when present. Each block contains a triangle side, so both are
nonempty for every choice of displaced coordinate.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Finset Atom.Triangle Spectral Matrix Arms

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {r s t : V} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) (u : Parameter V) (hrs : r ≠ s) (hrt : r ≠ t)
    (h₁ : Joined G r s) (h₂ : Joined G r t) (v : V)
    (F : E → Fin (m+2) × Fin (m+2) → ℝ)
    (hF : ∀ e, touch G r e → ∀ x y, F e (x,y) = (D.weights u).boundedAt D.K e x y)

include hrs hF in
theorem gram_left :
    gramOrder (cap V (4^8))
      (Modes.attach (fun x a => Real.sqrt (leftMass (D.graph u).μ r s t v x) *
        leftPart G F r s t v x a) (mat G (D.graph u).μ F r s))
      ((Arms.block h₁ t (onLeft G r v)).op (D.weights u) (fun _ => 2) D.K) := by
  let d := D.graph u
  have he (x : V → Fin (m+2)) (a : Fin (m+2)) :
      leftPart G F r s t v x a =
        ∏ e, if onLeft G r v e then incident G F r s t x a e else 1 := by
    refine prod_congr rfl fun e _ => ?_
    by_cases h : touch G v e ∧ v ≠ r
    · simp [onLeft,onRight,h]
    · simp [onLeft,onRight,h]
  simp_rw [he]
  exact D.gram_group u hrs h₁ t F hF (onLeft G r v) (leftMass d.μ r s t v)
    (leftMass_nonneg d.μ d.nonneg r s t v) id (left_bound d.one d.nonneg d.mass)

include hrt hF in
theorem gram_right :
    gramOrder (cap V (4^8))
      (Modes.attach (fun y a => Real.sqrt (ρ (D.graph u).μ r s t v y) *
        rightPart G F r s t v y a) (mat G (D.graph u).μ F r t))
      ((Arms.block h₂ s (onRight G r v)).op (D.weights u) (fun _ => 2) D.K) := by
  let d := D.graph u
  have he (y a : Fin (m+2)) :
      rightPart G F r s t v y a =
        ∏ e, if onRight G r v e then incident G F r t s (fun _ => y) a e else 1 := by
    refine prod_congr rfl fun e _ => ?_
    simp only [onRight,incident,and_comm]
  simp_rw [he]
  exact D.gram_group u hrt h₂ s F hF (onRight G r v) (ρ d.μ r s t v)
    (rho_nonneg d.μ d.nonneg r s t v) (fun y _ => y) (right_bound d.one d.nonneg d.mass)

set_option synthInstance.maxSize 512 in
include hrs hrt hF in
theorem cost_bound {δ : ℝ} (hd : 0 < δ) :
    Arms.cost G (D.graph u).μ (D.graph u).σ F r s t v δ ≤
      (cap V (4^8))^2 * rowHessian δ
        (((Arms.block h₁ t (onLeft G r v)).op (D.weights u) (fun _ => 2) D.K).fromCols
         ((Arms.block h₂ s (onRight G r v)).op (D.weights u) (fun _ => 2) D.K))
        (diagonal ((D.graph u).σ r)) :=
  rowHessian_gramOrder hd (one_le_pow₀ (by norm_num))
    ((D.gram_left (t:=t) u hrs h₁ v F hF).join (D.gram_right (s:=s) u hrt h₂ v F hF)) _

end Entangled.ContinuousGrid.WindowData
