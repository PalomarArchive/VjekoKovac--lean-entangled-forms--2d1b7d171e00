module

public import Entangled.PlaneRareRaw
public import Entangled.PlaneRareBound
public import Entangled.PlaneRowSteps
public import Entangled.MovePathSize
public import Entangled.MixedRareSchur

/-!
# Column comparison for the reweighted resolvent

The Schur bound for the actual exceptional kernel is uniform in
the cutoff. Multiplying its pointwise bound by δ absorbs the
remaining factor K. The resulting comparison uses the same
trace-log energies as the ordinary column estimates.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.RareStar
open Matrix Spectral Set Column Real Finset

private theorem abs_entry {I : Type} {u v : I → ℝ} {F : I → I → ℝ} {k : ℝ}
    (h : ∀ i j, |F i j| ≤ k) (x y : I) :
    |Atom.matrixOf u v F x y| ≤ k * (√(u x) * √(v y)) := by
  rw [Atom.matrixOf, Matrix.of_apply, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (sqrt_nonneg _)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (h x y) (by positivity))

private theorem ordinary_rows {V I : Type} [Fintype I] (A : RareStar V I)
    {X : V → I → ℝ} (hmass : ∀ i x, 0 < X i x)
    (htotal : ∀ i, ∑ x, X i x ≤ 4^8)
    (hf : ∀ i ∈ A.s, ∀ x y, |A.F i x y| ≤ 1) (i : V) (hi : i ∈ A.s) (x : I) :
    rowSq (A.edges X i) x ≤ (4^8 * A.radius X x)^2 := by
  rw [mul_pow]
  refine rowSq_from_mass _ _ (fun y => √(X i y)) ?_ ?_ x
  · simpa only [sq_sqrt (hmass _ _).le] using
      (htotal i).trans (show (4:ℝ)^8 ≤ (4^8)^2 by norm_num)
  · intro j y
    simpa only [one_mul, edges, radius] using abs_entry (u := X A.r) (v := X i) (hf i hi) j y

variable {V E : Type} [Fintype E] [DecidableEq V] {G : Graph V E} {L : Forms V}
    {P : Set V} {n m : ℕ} (A : RareStar V (Fin (m+2))) (D : WindowData G P L n m)
    {rev : Bool} (fit : A.Fits D rev) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    {t l δ M : ℝ} (ht : 0 < t) (p : V → ℝ)

include fit hα ht in
theorem weighted_schur :
    let U := A.reweight (D.data (t,p))
    let X := ((D.data (t,p)).reference n α (fun i => zero_lt_one.trans_le (hα i).1)).mass t p
    schurBound (U.S X) (4^8) (U.radius X) (fun y => √(X A.a y)) := by
  intro U X
  have hh := cone_path_schur G D.e D.U n p ht D.cutoff D.unit hα
  unfold U X radius
  rw [A.S_path D fit ht p, D.data_mass hα ht p, ShiftWeights.pathOp_massAt]
  simp only [reweight, fit.row, fit.col]
  cases rev
  · exact hh
  · exact hh.flip

include fit hα ht in
theorem weighted_exceptional (hd : 0 < δ) (hdk : δ * D.K ^ 4 ≤ 1) (hd' : δ ≤ 1/2) :
    let U := A.reweight (D.data (t,p))
    let X := ((D.data (t,p)).reference n α (fun i => zero_lt_one.trans_le (hα i).1)).mass t p
    exceptionalConst δ D.K (U.S X) ≤ 4 * (1 + 2 * (4^8)^2) := by
  intro U X
  have he : energy (D.K⁻¹ • U.S X) ≤ (4^8)^2 := by
    unfold U X
    rw [A.S_path D fit ht p, D.data_mass hα ht p, ← energy_transpose, transpose_smul]
    exact (coneWeights G D.e D.U n p ht D.cutoff D.unit).path_scaled_size rev
      le_rfl hα ht D.unit (cone_massAt_total G D.e D.U n p ht D.cutoff D.unit hα)
  unfold exceptionalConst
  refine (mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (add_nonneg hd.le (mul_nonneg zero_le_two (energy_nonneg _))))
    hdk).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (hd'.trans (by norm_num))
    (mul_le_mul_of_nonneg_left he zero_le_two)) (by norm_num)

private theorem combine {x y a b c d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : c ≤ d) :
    a*x + b*(c*y) ≤ (a + b*d)*(y+x) := by
  rw [add_mul, ← mul_assoc b c]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hy) ha)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb) hy).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) (mul_nonneg hb hd)))

variable [Fintype V]

include fit hα ht in
theorem comparison_weighted (hn : 0 < n) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hf : ∀ i ∈ A.s, ∀ x y, |A.F i x y| ≤ 1)
    (hd : 0 < δ) (hdk : δ * D.K ^ 4 ≤ 1) (hd' : δ ≤ 1/2) (hM : 1 ≤ M) :
    let R := (D.data (t,p)).reference n α (fun i => zero_lt_one.trans_le (hα i).1)
    let U := A.reweight (D.data (t,p))
    let X := R.mass t p
    let d := R.Z t p
    let Q := R.Q (U.E l) t p
    (-((A.ordinaryCost (4^8) (2 * (4^8)^2) M l + 16 * A.s.card * (4 * (1 + 2 * (4^8)^2))) *
      (exceptionalCost δ D.K (U.S X) (d A.a) + edgeCost δ (U.edges X) A.s d)) ≤
      Q A.a A.a - M * pairCost A.a A.s Q) := by
  intro R U X d Q
  have hm (i x) : 0 < R.mass t p i x := D.model_mass_pos A.r 0 hα (A.functional l) hn ht p i x
  have hh (i : V) : ∑ x, X i x ≤ 4^8 := by
    unfold X R
    rw [D.data_mass hα ht p]
    exact cone_massAt_total G D.e D.U n p ht D.cutoff D.unit hα i
  have hr (x) : 0 < U.radius X x := sqrt_pos_of_pos (hm _ _)
  have hc (y) : 0 < √(X A.a y) := sqrt_pos_of_pos (hm _ _)
  have hs : schurBound (U.S X) (4^8) (U.radius X) (fun y => √(X A.a y)) :=
    A.weighted_schur D fit hα ht p
  have hk₁ : 1 ≤ D.K := one_le_two.trans D.K_ge_two
  have hk := zero_lt_one.trans_le hk₁
  have he (x y) : |U.S X x y| ≤ D.K * (U.radius X x * √(X A.a y)) :=
    abs_entry (u := X A.r) (v := X A.a) (A.reweighted_bound D fit ht p) x y
  have hdk' : δ * D.K ≤ 4^8 := by
    have hk' : D.K ≤ D.K ^ 4 := le_self_pow₀ hk₁ (by decide)
    exact (mul_le_mul_of_nonneg_left hk' hd.le).trans (hdk.trans (by norm_num))
  have hp := product_kernel hr hc (by norm_num) hs hl hlb hk.le he hd hdk'
  have hl' : l ≤ 1 := by linarith only [hlb]
  have ho := hs.flip.op hc hr (by norm_num)
  have hrow := ordinary_rows U hm hh hf
  have hu := U.comparison ht hm hd (by positivity) hM (by norm_num)
    hk hl hl' hlb ho hp hrow
  refine le_trans (neg_le_neg ?_) hu
  have hM' := zero_le_one.trans hM
  exact combine (edgeCost_nonneg hd _ _ _) (gramHessian_nonneg hd _ _)
    (by unfold ordinaryCost; positivity) (by positivity) (by norm_num)
    (A.weighted_exceptional D fit hα ht p hd hdk hd')

end Entangled.ContinuousGrid.RareStar
