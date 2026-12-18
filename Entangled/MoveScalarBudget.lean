module

public import Entangled.MoveEdgeBudget
public import Entangled.MoveScalarSize

/-!
# Integrated scalar endpoint estimate of §4.3

The single-edge estimate holds at either orientation of a bounded edge,
for every admissible variance and each fixed positive scale and shift.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} [Fintype E] {m : ℕ}

theorem scalarEdge_budget (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e f : E) (rev : Bool) (n : ℕ) (hn : 0 < n)
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hS : ∀ i x, x ∉ S i → U i x = 0)
    {τ t : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : 0 < t)
    (y : V → ℝ) (α : V → ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (harea : τ * areas n m S f ≤ areas n m S e)
    (J : Plane → Fin (m+2) → Fin (m+2) → ℝ)
    (hJ : ∀ z x y, |J z x y| ≤ ‖shiftInput U f (x,y)‖) :
    (∫⁻ z, let W := coneWeights G e U n (center L z + y) ht hτ hU
           ENNReal.ofReal (W.mass * W.scalarEdge α f rev (J z))) ≤
        ENNReal.ofReal ((4:ℝ)^8) *
          (edgeBudget G L e f * axisCost τ ^ 2 * ENNReal.ofReal (areas n m S e)) := by
  refine le_trans ?_ (mul_le_mul_right
    (edgeHS_budget G L hL e f n hn S U hU hS hτ ht y α hα harea J hJ) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (4:ℝ)^8)]
  exact ENNReal.ofReal_le_ofReal (cone_scalar_edge G e U n _ ht hτ hU hα f rev (J z))

/-- The actual scalar endpoint on a bounded edge. The row can be either
endpoint. Ordinarily f is distinct from e. -/
theorem scalarEdge_original (G : Graph V E) (L : Forms V) (hL : Transverse G L)
    (e f : E) (rev : Bool) (n : ℕ) (hn : 0 < n)
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hS : ∀ i x, x ∉ S i → U i x = 0)
    {τ t : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) (ht : 0 < t)
    (y : V → ℝ) (α : V → ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (harea : τ * areas n m S f ≤ areas n m S e) :
    (∫⁻ z, let W := coneWeights G e U n (center L z + y) ht hτ hU
           ENNReal.ofReal (W.mass * W.scalarEdge α f rev
             (fun a b => (shiftInput U f (a,b)).re))) ≤
        ENNReal.ofReal ((4:ℝ)^8) *
          (edgeBudget G L e f * axisCost τ ^ 2 * ENNReal.ofReal (areas n m S e)) :=
  scalarEdge_budget G L hL e f rev n hn S U hU hS hτ ht y α hα harea
    (fun _ a b => (shiftInput U f (a,b)).re) (fun _ _ _ => Complex.abs_re_le_norm _)

end Entangled.ContinuousGrid
