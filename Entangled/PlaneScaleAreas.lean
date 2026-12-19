module

public import Entangled.PlaneRowSteps
public import Entangled.MoveEdgeWindow

/-!
# Logarithms in the integrated row estimates

The least-area edge contributes n₀ Hᵏ, where H = log(2/τ).
This is the restricted cost used in interpolation. At δ ≤ 1/2
the auxiliary logarithm is at least one.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Real Finset

theorem row_log_one {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) : 1 ≤ log (2/δ) := by
  have hc : (2:ℝ) * 2 ≤ 2 / δ := (le_div_iff₀ hd).mpr (by linarith)
  refine le_trans ?_ (log_le_log (by positivity) hc)
  rw [log_mul (by norm_num) (by norm_num)]
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

variable {V E : Type} [Fintype E] [Nonempty E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)

include hτ hm

theorem cost_eq (k : ℕ) :
    restrictedCost (k : ℝ) (areas n m S) = areas n m S D.e * D.H ^ k := by
  have hi : univ.inf' univ_nonempty (areas n m S) = areas n m S D.e :=
    le_antisymm (inf'_le _ (mem_univ D.e)) (le_inf' _ _ (fun i _ => hm i))
  have hr : 4 * (univ.sup' univ_nonempty (areas n m S) / areas n m S D.e) = 2 / D.τ :=
    by rw [hτ, div_div_eq_mul_div]; ring
  unfold restrictedCost H
  dsimp only
  rw [hi, hr, rpow_natCast]

theorem cost_two_eq :
    restrictedCost 2 (areas n m S) = areas n m S D.e * D.H^2 := by
  simpa only [Nat.cast_ofNat] using D.cost_eq S hτ hm 2

theorem cost_four_eq :
    restrictedCost 4 (areas n m S) = areas n m S D.e * D.H^4 := by
  simpa only [Nat.cast_ofNat] using D.cost_eq S hτ hm 4

end Entangled.ContinuousGrid.WindowData
