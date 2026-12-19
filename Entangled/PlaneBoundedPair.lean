module

public import Entangled.PlaneRowExterior
public import Entangled.PlaneScaleRows

/-!
# Row-square tests for several bounded edges

Split the incident kernels into two nonempty blocks. The off-diagonal
matrix estimate and the trace-log row test control the square of the
product by a graph constant times the least area and H⁴. The same
bound holds with the exterior distinguished kernel as a weight.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Spectral Matrix Finset
open scoped ENNReal

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E] [Nonempty E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β : ℝ} {r : V}
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) (hr : r ∈ P)
    (F : IncidentBlock G r I) (C : IncidentBlock G r J) (i : I) (j : J)
    (hdisj : ∀ k l, F.other k ≠ C.other l)

omit [Fintype V] [DecidableEq V] [Nonempty E] in
theorem tailDelta_weight : D.K * D.tailDelta ≤ 1 := by
  have hk := D.K_ge_two
  rw [tailDelta, ← div_eq_mul_inv, div_le_one (by positivity)]
  exact (show D.K ≤ 2 * D.K by linarith).trans (le_self_pow₀ (by linarith) (by decide))

include hτ hm hn hS hL ha hab hβ hr i j hdisj

theorem bounded_pair_test :
    (∫⁻ u, ENNReal.ofReal (energy ((F.op (D.weights u) (fun _ => 2) D.K)ᵀ *
      diagonal ((D.graph u).σ r) * C.op (D.weights u) (fun _ => 2) D.K)) ∂D.law a b β) ≤
      ENNReal.ofReal (12 * starCoeff G * (169 * rowCoeff G L) * (1+β)^3 *
        restrictedCost 4 (areas n m S)) := by
  have hc : 0 ≤ 12 * starCoeff G := mul_nonneg (by norm_num) (starCoeff_pos G).le
  have hd : D.tailDelta ≤ starCoeff G :=
    D.tailDelta_bounds.2.trans ((show (1:ℝ)/2 ≤ 1 by norm_num).trans (one_le_pow₀ (by norm_num)))
  have hα : ∀ _i : V, (2:ℝ) ∈ Icc (1:ℝ) 2 := fun _ => ⟨by norm_num, le_rfl⟩
  have h := D.join_row_tail S hτ hm hn hS hL ha hab hβ hr F C i j hdisj
  rw [mul_assoc (12 * starCoeff G), mul_assoc (12 * starCoeff G), ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (plain_pair_hessian D.tailDelta_bounds.1 hd
    (D.op_energy F hα u) (D.op_energy C hα u) ((D.graph u).σ r))

theorem exterior_pair_test (hi : F.other i = G.left D.e) (hj : C.other j = G.right D.e) :
    (∫⁻ u, ENNReal.ofReal (D.exteriorSquare F C i j u) ∂D.law a b β) ≤
      ENNReal.ofReal (12 * starCoeff G * (169 * rowCoeff G L) * (1+β)^3 *
        restrictedCost 4 (areas n m S)) := by
  rw [mul_assoc (12 * starCoeff G), mul_assoc (12 * starCoeff G)]
  exact D.exterior_of_join F C i j hi hj D.tailDelta_bounds.1 D.tailDelta_weight
    (D.join_row_tail S hτ hm hn hS hL ha hab hβ hr F C i j hdisj)

end Entangled.ContinuousGrid.WindowData
