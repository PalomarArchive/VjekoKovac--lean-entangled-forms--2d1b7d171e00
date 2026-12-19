module

public import Entangled.PlaneRareData

/-!
# Admissibility of the distinguished-edge Gaussian model

Both orientations use the same normalized exceptional matrix as in
the fixed-scale and motion bounds. The ordinary arms may form the empty
product. No regularity of the weights at the point is assumed here.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.RareStar
open Matrix Spectral Set

variable {V E : Type} [Fintype E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (A : RareStar V (Fin (m+2))) (D : WindowData G P L n m)

/-- The reweighted edge is exactly the least-area edge in one of the
two orientations. Only incidence is needed for the other arms. -/
structure Fits (rev : Bool) : Prop where
  row : A.r = if rev then G.right D.e else G.left D.e
  col : A.a = if rev then G.left D.e else G.right D.e
  raw : ∀ x y, A.U x y = (shiftInput D.U D.e (if rev then (y,x) else (x,y))).re
  joined : ∀ i ∈ A.s, Joined G A.r i

variable {rev : Bool} (fit : A.Fits D rev)
include fit

theorem joined_special : Joined G A.r A.a := by
  refine ⟨D.e, ?_⟩
  rw [fit.row, fit.col]
  cases rev
  · rfl
  · exact Set.pair_comm _ _

variable [DecidableEq V] {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    {t l : ℝ} (ht : 0 < t) (p : V → ℝ)

/-- The exceptional factor as a matrix at any array of masses. -/
theorem S_path (X : V → Fin (m+2) → ℝ) :
    (A.reweight (D.data (t,p))).S X =
      (coneWeights G D.e D.U n p ht D.cutoff D.unit).pathOp rev X := by
  let W := coneWeights G D.e D.U n p ht D.cutoff D.unit
  have hm : (D.data (t,p)).1 = W.mass := rfl
  have hl (x) : (D.data (t,p)).2 (G.left D.e) x = W.left x := by
    simp only [WindowData.data, coneData, ite_true]
    rfl
  have hr (x) : (D.data (t,p)).2 (G.right D.e) x = W.right x := by
    simp only [WindowData.data, coneData, ite_true, ite_eq_right (G.distinct D.e).symm]
    rfl
  have he (x y) : W.pathKernel x y =
      (shiftInput D.U D.e (x,y)).re * (W.mass / (W.left x * W.right y)) := by
    simp only [ShiftWeights.pathKernel, ShiftWeights.F, Atom.change, ite_true, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ext x y
  change _ = W.pathOp rev X x y
  simp only [S, reweight, Atom.matrixOf, Matrix.of_apply, fit.row, fit.col, fit.raw,
    ShiftWeights.pathOp, ShiftWeights.pathOriented, hm]
  cases rev <;> simp only [ite_true, Bool.false_eq_true, ite_false, Function.swap, he, hl, hr]
  ring

variable [Fintype V] (β : ℝ)
include hα

omit [Fintype V] in
include ht in
theorem op (hn : 0 < n) :
    let M := ((D.model A.r β hα (A.functional l)).R (t,p)).mass t p
    opSq ((A.reweight (D.data (t,p))).S M)ᵀ ((4^8)^2) := by
  intro M
  have hM : M = (coneWeights G D.e D.U n p ht D.cutoff D.unit).massAt α :=
    D.data_mass hα ht p
  rw [A.S_path D fit ht p, hM]
  exact (pathOp_estimates G D.e D.U n p ht D.cutoff D.unit hn hα rev).2

theorem admissible (hn : 0 < n) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4) :
    D.Admissible A.r β hα (A.functional l) := by
  let T := D.model A.r β hα (A.functional l)
  have ho (t : ℝ) (p : V → ℝ) (ht : 0 < t) :=
    A.op D fit hα ht p β (l := l) hn
  have hm {s : ℝ} (hs : 0 < s) := D.model_mass_pos A.r β hα (A.functional l) hn hs
  constructor
  · intro t p ht
    exact A.smooth_joint (D.data_coeff_pos ht p) (hm ht p)
      (small_of_op (ho t p ht) hl.le hlb)
  · intro t p ht i
    exact mul_nonneg (D.data_pos ht p).le
      ((A.reweight (D.data (t,p))).Q_nonneg ht (hm ht p) hl hlb (ho t p ht) i)
  · intro t p ht i hi hnot
    have ha : i ≠ A.a := fun e => hnot (e.symm ▸ A.joined_special D fit)
    have hc : i ∉ A.s := fun hi' => hnot (fit.joined i hi')
    have hu : (T.R (t,p)).P (T.E (t,p)) t p i = 0 ∧
        (T.R (t,p)).Q (T.E (t,p)) t p A.r i = 0 ∧
        (T.R (t,p)).Q (T.E (t,p)) t p i i = 0 :=
      (A.reweight (D.data (t,p))).inactive (T.R (t,p)) t p l i hi ha hc
    change T.P (t,p) i = 0 ∧ T.Q (t,p) A.r i = 0 ∧ T.Q (t,p) i i = 0
    simp only [Transport.Model.P, Transport.Model.Q, hu.1, hu.2.1, hu.2.2, mul_zero, and_self]

end Entangled.ContinuousGrid.RareStar
