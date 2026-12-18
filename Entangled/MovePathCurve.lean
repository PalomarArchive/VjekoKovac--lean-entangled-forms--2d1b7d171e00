module

public import Entangled.MoveCone
public import Entangled.MovePathCone
public import Entangled.MoveFactor

/-!
# Initial values on the cone curve

At parameter zero the weight curve gives exactly the shifted density
used in the fixed-scale projection. In particular its normalized
coordinate radii are those in the Schur estimates.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Motion Cone

variable {V E : Type} [Fintype E] [DecidableEq V] {m : ℕ} {t τ : ℝ}
    (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ)
    (p : V → ℝ) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (h : Regular n τ (shiftEnvelope U e) t (p (G.left e)) (p (G.right e)))
    (d : Velocity t)

theorem coneCurve_mass :
    (coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d).M 0 =
      (coneWeights G e U n p ht hτ hU).mass := by
  simp only [coneCurve, weightAlong, zero_mul, add_zero, zero_smul, coneWeights, normal]

theorem coneCurve_massAt (α : V → ℝ) (i : V) (x : Fin (m+2)) :
    let W := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
    varianceMass n m α t p i x * W.γ 0 i x = (coneWeights G e U n p ht hτ hU).massAt α i x := by
  intro W
  rw [Weights.γ, ShiftWeights.massAt]
  by_cases ha : i = G.left e
  · subst i
    rw [Atom.reweight_left, mul_div_assoc]
    simp only [W, coneCurve, ite_true, weightAlong, zero_mul, add_zero, zero_smul,
      coneWeights, normal, endpoint]
  by_cases hb : i = G.right e
  · subst i
    rw [Atom.reweight_right, mul_div_assoc]
    simp only [W, coneCurve, ite_true, ite_eq_right ha, weightAlong, zero_mul, add_zero, zero_smul,
      coneWeights, normal, endpoint]
  rw [Atom.reweight_other _ _ _ _ _ _ ha hb, W.other i ha hb, div_self W.pos.ne', mul_one]

theorem coneCurve_radius {L : ℝ} (α : V → ℝ) (i : V)
    (S : Slice (fun l => enlargedMass n m t (p l)) i L)
    (hS : S.μ = varianceMass n m α t p i) :
    let W := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
    W.radius S = fun x => Real.sqrt ((coneWeights G e U n p ht hτ hU).massAt α i x) := by
  intro W
  funext x
  rw [Weights.radius, ← Real.sqrt_mul (S.nonneg x), hS, coneCurve_massAt G e U n p ht hτ hU h d]

end Entangled.ContinuousGrid
