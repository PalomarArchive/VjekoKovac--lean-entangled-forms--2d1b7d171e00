module

public import Entangled.PlaneRowColumns

/-!
# An exterior distinguished edge between two ordinary blocks

The weight of a pair of column indices is the absolute distinguished
kernel on the two indicated coordinates. The two Schur estimates and
the upper bound are taken from the very same local graph.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Spectral Matrix Finset
open scoped ENNReal

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β A δ : ℝ} {r : V}
    (F : IncidentBlock G r I) (C : IncidentBlock G r J)

omit [Fintype V] [DecidableEq V] in
theorem weighted_columns (u : Parameter V) (i : I) (w : Fin (m+2) → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hs : ∑ x, (D.weights u).μ (F.other i) x * w x ≤ 4^8) :
    (∑ y : I → Fin (m+2), w (y i) * rowSq (F.op (D.weights u) (fun _ => 2) D.K)ᵀ y) ≤
      starCoeff G := by
  let W := D.weights u
  have hn := W.nonneg (positiveScale_pos u.1)
  have hc := W.total_mass (positiveScale_pos u.1)
  have hi := Fintype.card_le_of_injective F.edge F.edge.injective
  simp_rw [mul_comm _ (w _)] at hs
  rw [IncidentBlock.op, ShiftWeights.massAt_two]
  exact (weighted_massBlock_col (hn r) (fun k => hn (F.other k)) (hc r)
    (fun k => hc (F.other k)) (F.kernel_bound W (le_refl D.K) D.unit) i w hw hs).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hi 1))

def exteriorSquare (i : I) (j : J) (u : Parameter V) :=
  let X := F.op (D.weights u) (fun _ => 2) D.K
  let Y := C.op (D.weights u) (fun _ => 2) D.K
  pairEnergy (fun x y => |(D.graph u).F D.e (x i,y j)|)
    (Xᵀ * diagonal ((D.graph u).σ r) * Y)

omit [Fintype V] [DecidableEq V] in
theorem exterior_point (i : I) (j : J)
    (hi : F.other i = G.left D.e) (hj : C.other j = G.right D.e)
    (hd : 0 < δ) (hk : D.K * δ ≤ 1) (u : Parameter V) :
    D.exteriorSquare F C i j u ≤
      12 * starCoeff G * rowHessian δ ((F.op (D.weights u) (fun _ => 2) D.K).fromCols
        (C.op (D.weights u) (fun _ => 2) D.K)) (diagonal ((D.graph u).σ r)) := by
  refine pairEnergy_hessian hd (starCoeff_pos G).le (fun _ _ => abs_nonneg _) ?_ ?_ ?_ _
  · intro x y
    exact (mul_le_mul_of_nonneg_right ((D.graph u).upper _) hd.le).trans
      (hk.trans (one_le_pow₀ (by norm_num)))
  · intro y
    refine D.weighted_columns F u i (fun x => |(D.graph u).F D.e (x,y j)|)
      (fun _ => abs_nonneg _) ?_
    rw [hi]
    exact (D.graph u).col _
  intro x
  refine D.weighted_columns C u j (fun y => |(D.graph u).F D.e (x i,y)|)
    (fun _ => abs_nonneg _) ?_
  rw [hj]
  exact (D.graph u).row _

omit [DecidableEq V] in
theorem exterior_of_join (i : I) (j : J)
    (hi : F.other i = G.left D.e) (hj : C.other j = G.right D.e)
    (hd : 0 < δ) (hk : D.K * δ ≤ 1)
    (h : (∫⁻ u, ENNReal.ofReal (rowHessian δ ((F.op (D.weights u) (fun _ => 2) D.K).fromCols
      (C.op (D.weights u) (fun _ => 2) D.K)) (diagonal ((D.graph u).σ r))) ∂D.law a b β) ≤
      ENNReal.ofReal A) :
    (∫⁻ u, ENNReal.ofReal (D.exteriorSquare F C i j u) ∂D.law a b β) ≤
      ENNReal.ofReal (12 * starCoeff G * A) := by
  have hc : 0 ≤ 12 * starCoeff G := mul_nonneg (by norm_num) (starCoeff_pos G).le
  rw [ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (D.exterior_point F C i j hi hj hd hk u)

end Entangled.ContinuousGrid.WindowData
