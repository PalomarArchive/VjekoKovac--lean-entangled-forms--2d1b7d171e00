module

public import Entangled.GridTransfer
public import Entangled.RealShift
public import Entangled.ShiftCells

/-!
# From real Gaussian cell estimates to the complex shifted response

This is the graph-dependent side of the finite-table reduction. The
hypothesis uses the actual finite graph contraction with unit-bounded
multipliers and includes only finite scale intervals. Its constant must
be uniform in the interval, selections, and mesh.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Transfer
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [Nonempty E]

/-- On the real tables the cost uses one scalar-valued product sum for each
triple of parameters. The outside label carries zero input. -/
def RealWindows (G : Graph V E) (P : Set V) (L : Forms V) (c M k : ℝ) : Prop :=
  ∀ n j : ℕ, 0 < n →
    let m := 2^j - 1
    ∀ S : E → Finset (Fin (m+1) × Fin (m+1)), (∀ i, (S i).Nonempty) →
    ∀ U : E → Fin (m+1) × Fin (m+1) → ℂ,
      (∀ i x, ‖U i x‖ ≤ 1) → (∀ i x, x ∉ S i → U i x = 0) →
      (∀ i x, (U i x).im = 0) → ∀ β : ℝ, 1 < β →
      ∀ a b : ℝ, 0 < a → a ≤ b →
      (∫⁻ t in Ioc a b, shifted (fun t y => ∫⁻ z, ‖unitShiftTable n m G P L U t y z‖ₑ)
        β t * ENNReal.ofReal t⁻¹) ≤ ENNReal.ofReal ((1+β)^c) *
        (ENNReal.ofReal M * ENNReal.ofReal (restrictedCost k (areas n m S)))

/-- The factor 2 per edge comes from real and imaginary parts. The factor
√2 per vertex reverses the unit normalization of the multipliers. -/
theorem shift_of_real_windows (G : Graph V E) (P : Set V) (L : Forms V)
    (ht : Transverse G L) {c M k : ℝ} (hw : RealWindows G P L c M k) :
    ShiftTests G P L c (2 ^ Fintype.card E * (Real.sqrt 2 ^ Fintype.card V * M)) k := by
  intro n j hn m S hS U hU hZ β hβ
  let R := ENNReal.ofReal ((1+β)^c) *
    (ENNReal.ofReal M * ENNReal.ofReal (restrictedCost k (areas n m S)))
  refine (complex_shift_of_real G P L ht β n m S
    (ENNReal.ofReal (Real.sqrt 2 ^ Fintype.card V) * R) ?_ U hU hZ).trans_eq ?_
  · intro W hW hS' hreal
    rw [unitShiftTable_scales]
    exact mul_le_mul_right (scales_of_windows _ _ (hw n j hn S hS W hW hS' hreal β hβ)) _
  · unfold R
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ Fintype.card E),
      ENNReal.ofReal_mul (by positivity : 0 ≤ Real.sqrt 2 ^ Fintype.card V),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
    ac_rfl

end Entangled.ContinuousGrid
