module

public import Entangled.PlaneIBPGrowth
public import Entangled.PlaneRegularModel

/-!
# Scalar growth on a positive scale window

The factor depending on τ is used to prove absolute integrability.
The final boundary and motion budgets do not spend this factor.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Transport

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {α : V → ℝ} {a : ℝ}

def scalar_growth (β : ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (K : Fin (m+2) → Fin (m+2) → ℝ) (hL : Transverse G L) {r i : V}
    (hj : Joined G r i) (hn : 0 < n) (ha : 0 < a) (b : ℝ) (hβ : 0 < β)
    (hK : ∀ x y, |K x y| ≤ 1) (hl : ∀ y, K 0 y = 0) (hr : ∀ x, K x 0 = 0) :
    (D.model r β hα (fun _ => Reference.scalar r i K)).Growth a b := by
  let T := D.model r β hα (fun _ => Reference.scalar r i K)
  refine T.growth_pair hL hj n m hn ha b hβ (6 * (D.τ⁻¹ * 4^8)^3) ?_
  intro t p ht
  have hpos := D.cutoff.1
  let B := (D.τ⁻¹ * 4^8)^3 * boundedPair n m t (p r) (p i)
  have hc : 0 ≤ B := mul_nonneg (by positivity) (boundedPair_nonneg n m ht _ _)
  have hle : 3 * B ≤ 6 * B := mul_le_mul_of_nonneg_right (by norm_num) hc
  obtain ⟨_,h₁,h₂,h₃⟩ := D.scalar_model_bounds β hα K r i hK hl hr ht p
  rw [mul_assoc]
  exact ⟨mul_nonneg (by norm_num) hc, fun j => (h₁ j).trans hle,
    fun j => (h₂ j).trans hle, h₃⟩

end Entangled.ContinuousGrid.WindowData
