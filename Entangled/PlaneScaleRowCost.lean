module

public import Entangled.PlaneScaleAreas
public import Entangled.PlaneScaleLog
public import Entangled.PlaneRowIntegral

/-!
# The cost of the mixed column terms of a logarithmic star

The auxiliary single-edge estimate contributes one logarithm and
the mixed Hessian contributes a second. Only the velocity contributes
a further power of 1 + β.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Real Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (L : Forms V) {β δ : ℝ}

def mixedBase :=
  152 * (3 + 2 * (1 + starCoeff G + starCoeff G)^2) * (starCoeff G ^ Fintype.card V)^4

omit [DecidableEq V] in
theorem mixedBase_nonneg : 0 ≤ mixedBase G := by
  unfold mixedBase
  positivity

def rowCoeff :=
  2 * (logCoeff G L + Reference.velocityCost L * mixedBase G *
    Fintype.card V * (Fintype.card V * (2 * logCoeff G L)))

theorem rowCoeff_nonneg : 0 ≤ rowCoeff G L := by
  have hh := logCoeff_nonneg G L
  have hv := zero_le_one.trans (Reference.velocityCost_one L)
  have hc := mixedBase_nonneg G
  unfold rowCoeff
  positivity

theorem log_row_coeff_bound (r : V) {R : ℝ} (hR : 0 ≤ R) (hβ : 0 < β)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    logRowBound L r β (logCoeff G L * (1+β)^2 * log (2/δ) * R) (mixedCoeff G δ)
      (2 * (logCoeff G L * (1+β)^2 * log (2/δ) * R)) ≤
      rowCoeff G L * (1+β)^3 * log (2/δ)^2 * R := by
  have hh := logCoeff_nonneg G L
  have hv := zero_le_one.trans (Reference.velocityCost_one L)
  have hc := mixedBase_nonneg G
  have hl := row_log_one hd hd'
  have he : mixedCoeff G δ = mixedBase G * log (2/δ) := by
    unfold mixedCoeff mixedBase
    ring
  have hn : ((univ.erase r).card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast card_le_univ (univ.erase r)
  have hb : 1 ≤ 1 + β := le_add_of_nonneg_right hβ.le
  unfold logRowBound
  rw [he]
  refine le_trans (b := 2 * (logCoeff G L * (1+β)^3 * log (2/δ)^2 * R +
    Reference.velocityCost L * (1+β) * (mixedBase G * log (2/δ)) * Fintype.card V *
      (Fintype.card V * (2 * (logCoeff G L * (1+β)^2 * log (2/δ) * R))))) ?_ ?_
  · have hs : log (2/δ) ≤ log (2/δ)^2 := by nlinarith
    have hu : (1+β)^2 ≤ (1+β)^3 := pow_le_pow_right₀ hb (by norm_num)
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hu hh) hs (by positivity) (by positivity)) hR)
      (by gcongr)) zero_le_two
  · unfold rowCoeff
    exact le_of_eq (by ring)

variable [Nonempty E] {G L} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)

include hτ hm in
theorem log_row_tail_bound (hβ : 0 < β) :
    rowCoeff G L * (1+β)^3 * log (2/D.tailDelta)^2 * restrictedCost 2 (areas n m S) ≤
      (169 * rowCoeff G L) * (1+β)^3 * restrictedCost 4 (areas n m S) := by
  have hh := D.H_ge_one S hτ
  have hl := zero_le_one.trans (row_log_one D.tailDelta_bounds.1 D.tailDelta_bounds.2)
  have hR := restrictedCost_two_nonneg n m S
  have hc := rowCoeff_nonneg G L
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl (D.tailDelta_log hh) 2) (by positivity)) hR).trans_eq ?_
  rw [D.cost_two_eq S hτ hm, D.cost_four_eq S hτ hm]
  ring

end Entangled.ContinuousGrid.WindowData
