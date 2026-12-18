module

public import Entangled.MoveEdgeWindow
public import Entangled.MoveScalarBudget
public import Entangled.MoveScalarIntegral

/-!
# Scalar bounds in the support normalization of the finite-window test

The only size of a support occurring on the right is the restricted
cost with exponent two. All factors preceding this cost are independent
of the mesh, the scale endpoints and the shifts.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Motion
open scoped ENNReal

variable {V E : Type} [Fintype E] [Nonempty E] {G : Graph V E} {L : Forms V}
    {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)

include hτ hm

/-- Scalar endpoint in either orientation, uniform in the chosen edge. -/
theorem scalar_endpoint (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (f : E) (rev : Bool) {t : ℝ} (ht : 0 < t)
    (y α : V → ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) :
    (∫⁻ z, let W := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
           ENNReal.ofReal (W.mass * W.scalarEdge α f rev
             (fun a b => (shiftInput D.U f (a,b)).re))) ≤
        ENNReal.ofReal ((4:ℝ)^8) *
          (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S))) :=
  (scalarEdge_original G L hL D.e f rev n hn S D.U D.unit hS D.cutoff ht y α hα
    (D.area_cutoff S hτ f)).trans (mul_le_mul_right (D.edge_cost_le S hτ hm f) _)

/-- Conversion of the global variation budget with the simultaneous
quantifier over shifts in §6.1 to the restricted cost. -/
theorem motion_cost_le :
    jac G L D.e * (8 * axisCost D.τ ^ 2 * ENNReal.ofReal (areas n m S D.e)) ≤
      8 * (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S))) := by
  have hj : jac G L D.e ≤ edgeBudget G L D.e D.e := le_add_left le_rfl
  refine le_trans ?_ (mul_le_mul_right (D.edge_cost_le S hτ hm D.e) _)
  refine (mul_le_mul_left hj _).trans_eq ?_
  ac_rfl

/-- Instantaneous scalar and signed-insertion errors integrated over the
full positive scale axis. It suffices to realize the weight path and
its local speed bound almost everywhere. -/
theorem scalar_errors [Fintype V] [DecidableEq V]
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (Y : ℝ → V → ℝ)
    (r i j : V) (K : Fin (m+2) → Fin (m+2) → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    (α : V → ℝ) (hα : ∀ l, α l ∈ Icc (1:ℝ) 2)
    (M : ℝ → Plane → ℝ → ℝ) (γ : ℝ → Plane → ℝ → V → Fin (m+2) → ℝ)
    (hpath : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ z ∂volume,
      ∃ W : Weights V (Fin (m+2)) (fun l => enlargedMass n m t ((center L z + Y t) l)) D.τ,
      M t z = W.M ∧ γ t z = W.γ ∧ ENNReal.ofReal (W.M 0 * W.e) ≤ ENNReal.ofReal t *
        coneMotion n D.τ (shiftEnvelope D.U D.e) t
          (L (G.left D.e) z + Y t (G.left D.e), L (G.right D.e) z + Y t (G.right D.e))) :
    (∫⁻ t in Ioi (0:ℝ), (∫⁻ z, scalarMotionError n m r i j K α (fun l => (hα l).1)
        t (center L z + Y t) (M t z) (γ t z)) * ENNReal.ofReal t⁻¹) ≤
      ENNReal.ofReal (16 * ((4:ℝ)^8 * 2)^3) *
        (8 * (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)))) :=
  (scalarMotion_integral G L hL D.e n hn S D.U D.unit hS D.cutoff Y r i j K hK
    α (fun l => (hα l).1) (fun l => (hα l).2) M γ hpath).trans
    (mul_le_mul_right (D.motion_cost_le S hτ hm) _)

end Entangled.ContinuousGrid.WindowData
