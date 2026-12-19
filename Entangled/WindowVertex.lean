module

public import Entangled.PlaneVertex
public import Entangled.WindowEntries
public import Entangled.WindowHessian

/-!
# Measurable vertex tests for graph summation

Both tests are nonnegative, measurable and integrable under the actual
window law. Here the bound is on the real Lebesgue integral, and the
measurability statements are available separately for finite sums.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Spectral Matrix Finset Real
open scoped ENNReal

theorem Column.Diagonal.of_lintegral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {M : ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (hM : 0 ≤ M)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal M) : Diagonal μ f M := by
  refine ⟨ae_of_all _ hn, ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩, ?_⟩
  · simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hM)

namespace WindowData
variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β δ : ℝ} {r : V}
    (F : IncidentBlock G r I) (C : IncidentBlock G r J)

omit [Fintype V] [DecidableEq V] in
theorem starSquare_measurable : Measurable (D.starSquare F) := by
  have hf (i : I) (x y : Fin (m+2)) : Measurable (fun u => D.arm F u i x y) :=
    D.graph_F_measurable _ _
  unfold starSquare rowSum
  refine Finset.measurable_fun_sum _ fun y _ => Measurable.fun_mul
    (Finset.measurable_fun_prod _ fun i _ => D.graph_μ_measurable _ _) ?_
  exact (Finset.measurable_fun_sum _ fun x _ => Measurable.fun_mul
    ((D.graph_μ_measurable r x).fun_mul (D.graph_σ_measurable r x))
    (Finset.measurable_fun_prod _ fun i _ => hf i x (y i))).pow_const 2

omit [Fintype V] [DecidableEq V] in
theorem starSquare_nonneg (u : Parameter V) : 0 ≤ D.starSquare F u := by
  refine sum_nonneg fun y _ => mul_nonneg (prod_nonneg fun i _ => ?_) (sq_nonneg _)
  exact (D.graph u).nonneg _ _

omit [Fintype V] [DecidableEq V] in
theorem star_hessian_measurable (hd : 0 < δ) :
    Measurable (fun u => rowHessian δ (F.op (D.weights u) (fun _ => 2) D.K)
      (diagonal ((D.graph u).σ r))) :=
  measurable_rowHessian_of_entries _ _ hd (D.graph_op_measurable F) (D.graph_σ_measurable r)

omit [Fintype V] [DecidableEq V] in
theorem join_hessian_measurable (hd : 0 < δ) :
    Measurable (fun u => rowHessian δ ((F.op (D.weights u) (fun _ => 2) D.K).fromCols
      (C.op (D.weights u) (fun _ => 2) D.K)) (diagonal ((D.graph u).σ r))) := by
  refine measurable_rowHessian_of_entries _ _ hd ?_ (D.graph_σ_measurable r)
  intro x y
  cases y with
  | inl z => exact D.graph_op_measurable F x z
  | inr z => exact D.graph_op_measurable C x z

variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) (hr : r ∈ P)

include hτ hm hn hS hL ha hab hβ hr

theorem vertex_integral (i : I) :
    Column.Diagonal (D.law a b β) (D.starSquare F)
      (vertexCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  have hc := vertexCoeff_nonneg G L
  have hu := D.H_ge_one S hτ
  have hp : 0 ≤ areas n m S D.e := by unfold areas; positivity
  exact Column.Diagonal.of_lintegral (D.starSquare_measurable F) (D.starSquare_nonneg F)
    (by rw [D.cost_five_eq S hτ hm]; positivity) (D.vertex_test S hτ hm hn hS hL ha hab hβ hr F i)

theorem star_hessian_integral (hd : 0 < δ) (hd' : δ ≤ 1/2) (i : I) :
    Column.Diagonal (D.law a b β) (fun u => rowHessian δ
      (F.op (D.weights u) (fun _ => 2) D.K) (diagonal ((D.graph u).σ r)))
      (rowCoeff G L * (1+β)^3 * log (2/δ)^2 * restrictedCost 2 (areas n m S)) := by
  have hc := rowCoeff_nonneg G L
  have hp := restrictedCost_two_nonneg n m S
  exact Column.Diagonal.of_lintegral (D.star_hessian_measurable F hd)
    (fun _ => gramHessian_nonneg hd _ _) (by positivity)
    (D.star_row_uniform S hτ hm hn hS hL ha hab hβ hr hd hd' F i)

theorem join_hessian_integral (hd : 0 < δ) (hd' : δ ≤ 1/2) (i : I) (j : J)
    (hdisj : ∀ k l, F.other k ≠ C.other l) :
    Column.Diagonal (D.law a b β) (fun u => rowHessian δ
      ((F.op (D.weights u) (fun _ => 2) D.K).fromCols (C.op (D.weights u) (fun _ => 2) D.K))
      (diagonal ((D.graph u).σ r)))
      (rowCoeff G L * (1+β)^3 * log (2/δ)^2 * restrictedCost 2 (areas n m S)) := by
  have hc := rowCoeff_nonneg G L
  have hp := restrictedCost_two_nonneg n m S
  exact Column.Diagonal.of_lintegral (D.join_hessian_measurable F C hd)
    (fun _ => gramHessian_nonneg hd _ _) (by positivity)
    (D.join_row_uniform S hτ hm hn hS hL ha hab hβ hr hd hd' F C i j hdisj)

end WindowData
end Entangled.ContinuousGrid
