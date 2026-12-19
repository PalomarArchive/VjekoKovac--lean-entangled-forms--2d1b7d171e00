module

public import Entangled.PlaneBoundedPair
public import Entangled.PlaneRecovery
public import Entangled.PlaneScalar

/-!
# One cost for the second vertex estimate

For the single ordinary edge, multiple bounded edges, and any star
containing the distinguished edge, take the largest of the three
coefficients. The powers (1 + β)⁴ and H⁵ dominate the corresponding
powers in each of the three bounds.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def vertexCoeff (G : Graph V E) (L : Forms V) :=
  max (scalarCoeff G L / 2)
    (max (12 * starCoeff G * (169 * rowCoeff G L)) (recoveryCoeff G L recoveryLimit))

theorem vertexCoeff_nonneg (G : Graph V E) (L : Forms V) : 0 ≤ vertexCoeff G L :=
  le_max_of_le_left (div_nonneg (scalarCoeff_nonneg G L) zero_le_two)

variable [Nonempty E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} {β : ℝ}
    (D : WindowData G P L n m) (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)

include hτ hm

omit [Fintype V] [DecidableEq V] in
theorem cost_five_eq :
    restrictedCost 5 (areas n m S) = areas n m S D.e * D.H^5 := by
  simpa only [Nat.cast_ofNat] using D.cost_eq S hτ hm 5

theorem vertex_cost (hβ : 0 < β) :
    let T := vertexCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S)
    (scalarCoeff G L * (1+β)^2 * restrictedCost 2 (areas n m S) / 2 ≤ T) ∧
    (12 * starCoeff G * (169 * rowCoeff G L) * (1+β)^3 * restrictedCost 4 (areas n m S) ≤ T) ∧
    (recoveryCoeff G L recoveryLimit * (1+β)^4 * restrictedCost 5 (areas n m S) ≤ T) := by
  dsimp only
  rw [D.cost_two_eq S hτ hm, D.cost_four_eq S hτ hm, D.cost_five_eq S hτ hm]
  have hH := D.H_ge_one S hτ
  have hx : 1 ≤ 1+β := le_add_of_nonneg_right hβ.le
  have hn : 0 ≤ areas n m S D.e := by unfold areas; positivity
  have hv := vertexCoeff_nonneg G L
  have hs : scalarCoeff G L / 2 ≤ vertexCoeff G L := le_max_left _ _
  have hb : 12 * starCoeff G * (169 * rowCoeff G L) ≤ vertexCoeff G L :=
    le_max_of_le_right (le_max_left _ _)
  have he : recoveryCoeff G L recoveryLimit ≤ vertexCoeff G L :=
    le_max_of_le_right (le_max_right _ _)
  refine ⟨?_,?_,?_⟩
  · rw [← div_mul_eq_mul_div, ← div_mul_eq_mul_div]
    gcongr
    all_goals norm_num
  · gcongr
    all_goals norm_num
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity))
      (by positivity)

end Entangled.ContinuousGrid.WindowData
