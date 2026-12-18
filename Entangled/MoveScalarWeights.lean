module

public import Entangled.MoveScalarGrid
public import Entangled.MoveWeights

/-!
# Scalar motion for the endpoint and normalizing weights

The bounds depend on the sum e of the endpoint and normalizer speeds.
The floor τ is used to justify division, with no negative power of τ in
the resulting constants.
-/
@[expose] public noncomputable section
namespace Entangled.Motion.Weights
open ContinuousGrid

variable {V : Type} [Fintype V] [DecidableEq V] {n m : ℕ} {t τ : ℝ} {p : V → ℝ}

/-- Weight derivatives of the normalised scalar energy and its first
measure variation at an arbitrary vertex j. -/
theorem scalar_motion (W : Weights V (Fin (m+2)) (fun l => enlargedMass n m t (p l)) τ)
    (r i j : V) (K : Fin (m+2) → Fin (m+2) → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    (α : V → ℝ) (hα : ∀ l, 1 ≤ α l) (hα' : ∀ l, α l ≤ 2) (ht : 0 < t) :
    let R := fun s => Reference.grid n m (W.γ s) α (fun l => zero_lt_one.trans_le (hα l))
    (∃ d : ℝ, HasDerivAt (fun s => W.M s * Reference.scalar r i K ((R s).mass t p)) d 0 ∧
      |d| ≤ 4 * (4^8 * 2)^3 * W.M 0 * W.e) ∧
    (∃ d : ℝ, HasDerivAt (fun s => W.M s * (R s).A (Reference.scalar r i K) t p j) d 0 ∧
      |d| ≤ 12 * (4^8 * 2)^3 * W.M 0 * W.e) :=
  Reference.scalar_grid_motion n m r i j K hK α hα hα' ht p zero_le_two W.e_nonneg
    W.diffM W.pos.le W.dM_le W.γ_deriv (fun i a => (W.γpos i a).le)
    (fun l => (W.mass l).trans one_le_two) W.motion

end Entangled.Motion.Weights
