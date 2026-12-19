module

public import Entangled.PlaneScaleRowCost
public import Entangled.PlaneStars
public import Entangled.PlaneRowStars

/-!
# Integrated estimates on the original-variance stars in §6.2

For every positive scale window and every positive shift variance,
one or two incident blocks satisfy the logarithmic row test. Both
statements apply to all regularizations in (0, 1/2]. Two
bounds specialize to the parameter used in the resolvent tail.
The final two statements take the form needed in §2.3.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Spectral Matrix Finset Real
open scoped ENNReal

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E] [Nonempty E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β δ : ℝ} {r : V}
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) (hr : r ∈ P)

include hτ hm hn hS hL ha hab hβ hr

theorem star_row_uniform (hd : 0 < δ) (hd' : δ ≤ 1/2) (F : IncidentBlock G r I) (i : I) :
    (∫⁻ u, ENNReal.ofReal (rowHessian δ (F.op (D.weights u) (fun _ => 2) D.K)
      (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤
      ENNReal.ofReal (rowCoeff G L * (1+β)^3 * log (2/δ)^2 * restrictedCost 2 (areas n m S)) := by
  let : Nonempty I := ⟨i⟩
  exact (D.star_row_budget F ha hβ hn hr hd hd'
    (D.star_heat S hτ hm hn hS hL ha hab hβ (rowVariance_mem r) hd hd' F i)
    (D.auxiliary_bound S hτ hm hn hS hL ha hab hβ (rowVariance_mem r) hd hd')).trans
    (ENNReal.ofReal_le_ofReal (log_row_coeff_bound G L r
      (restrictedCost_two_nonneg n m S) hβ hd hd'))

theorem join_row_uniform (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (F : IncidentBlock G r I) (C : IncidentBlock G r J) (i : I) (j : J)
    (hdisj : ∀ k l, F.other k ≠ C.other l) :
    (∫⁻ u, ENNReal.ofReal (rowHessian δ ((F.op (D.weights u) (fun _ => 2) D.K).fromCols
      (C.op (D.weights u) (fun _ => 2) D.K)) (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤
      ENNReal.ofReal (rowCoeff G L * (1+β)^3 * log (2/δ)^2 * restrictedCost 2 (areas n m S)) := by
  let : Nonempty I := ⟨i⟩
  exact (D.join_row_budget F C hdisj ha hβ hn hr hd hd'
    (D.join_heat S hτ hm hn hS hL ha hab hβ (rowVariance_mem r) hd hd' F C i j)
    (D.auxiliary_bound S hτ hm hn hS hL ha hab hβ (rowVariance_mem r) hd hd')).trans
    (ENNReal.ofReal_le_ofReal (log_row_coeff_bound G L r
      (restrictedCost_two_nonneg n m S) hβ hd hd'))

theorem star_row_tail (F : IncidentBlock G r I) (i : I) :
    (∫⁻ u, ENNReal.ofReal (rowHessian D.tailDelta (F.op (D.weights u) (fun _ => 2) D.K)
      (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤
      ENNReal.ofReal ((169 * rowCoeff G L) * (1+β)^3 * restrictedCost 4 (areas n m S)) :=
  (D.star_row_uniform S hτ hm hn hS hL ha hab hβ hr
    D.tailDelta_bounds.1 D.tailDelta_bounds.2 F i).trans
      (ENNReal.ofReal_le_ofReal (D.log_row_tail_bound S hτ hm hβ))

theorem join_row_tail (F : IncidentBlock G r I) (C : IncidentBlock G r J)
    (i : I) (j : J) (hdisj : ∀ k l, F.other k ≠ C.other l) :
    (∫⁻ u, ENNReal.ofReal (rowHessian D.tailDelta ((F.op (D.weights u) (fun _ => 2) D.K).fromCols
      (C.op (D.weights u) (fun _ => 2) D.K)) (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤
      ENNReal.ofReal ((169 * rowCoeff G L) * (1+β)^3 * restrictedCost 4 (areas n m S)) :=
  (D.join_row_uniform S hτ hm hn hS hL ha hab hβ hr
    D.tailDelta_bounds.1 D.tailDelta_bounds.2 F C i j hdisj).trans
      (ENNReal.ofReal_le_ofReal (D.log_row_tail_bound S hτ hm hβ))

omit hn hS hL ha hab hr in
theorem log_row_test_bound (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    rowCoeff G L * (1+β)^3 * log (2/δ)^2 * restrictedCost 2 (areas n m S) ≤
      rowCoeff G L * (1+β)^4 * areas n m S D.e * (D.H + log (2/δ))^4 := by
  have hh := D.H_ge_one S hτ
  have hl := row_log_one hd hd'
  have hc := rowCoeff_nonneg G L
  have hn : 0 ≤ areas n m S D.e := by unfold areas; positivity
  have hb : (1+β)^3 ≤ (1+β)^4 := pow_le_pow_right₀
    (le_add_of_nonneg_right hβ.le) (by norm_num)
  have he : log (2/δ) ≤ D.H + log (2/δ) := le_add_of_nonneg_left (zero_le_one.trans hh)
  have hf : D.H ≤ D.H + log (2/δ) := le_add_of_nonneg_right (zero_le_one.trans hl)
  rw [D.cost_two_eq S hτ hm]
  refine le_trans (b := rowCoeff G L * (1+β)^4 * (D.H + log (2/δ))^2 *
    (areas n m S D.e * (D.H + log (2/δ))^2)) ?_ (le_of_eq (by ring))
  exact mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hb hc) (pow_le_pow_left₀ (by positivity) he 2)
      (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf 2) hn)
    (by positivity) (by positivity)

/-- The single-block version of the first vertex estimate in §2.3. -/
theorem star_test (hd : 0 < δ) (hd' : δ ≤ 1/2) (F : IncidentBlock G r I) (i : I) :
    (∫⁻ u, ENNReal.ofReal (rowHessian δ (F.op (D.weights u) (fun _ => 2) D.K)
      (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤
      ENNReal.ofReal (rowCoeff G L * (1+β)^4 * areas n m S D.e * (D.H + log (2/δ))^4) :=
  (D.star_row_uniform S hτ hm hn hS hL ha hab hβ hr hd hd' F i).trans
    (ENNReal.ofReal_le_ofReal (D.log_row_test_bound S hτ hm hβ hd hd'))

/-- The two-block version of the first vertex estimate in §2.3. -/
theorem join_test (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (F : IncidentBlock G r I) (C : IncidentBlock G r J) (i : I) (j : J)
    (hdisj : ∀ k l, F.other k ≠ C.other l) :
    (∫⁻ u, ENNReal.ofReal (rowHessian δ ((F.op (D.weights u) (fun _ => 2) D.K).fromCols
      (C.op (D.weights u) (fun _ => 2) D.K)) (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤
      ENNReal.ofReal (rowCoeff G L * (1+β)^4 * areas n m S D.e * (D.H + log (2/δ))^4) :=
  (D.join_row_uniform S hτ hm hn hS hL ha hab hβ hr hd hd' F C i j hdisj).trans
    (ENNReal.ofReal_le_ofReal (D.log_row_test_bound S hτ hm hβ hd hd'))

end Entangled.ContinuousGrid.WindowData
