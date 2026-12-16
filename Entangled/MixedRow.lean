module

public import Entangled.MixedExpectation
public import Entangled.Summation

/-!
# The tilted row measure at a dyadic split

A cell in the parent row has a digit given by x. The factor q on the
chosen digit reweights its measure. The supporting-plane inequality is
applied to the Gram matrices, which are affine in the new densities.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Ω]

omit [DecidableEq J] in
/-- Convexity at the weighted mean of the Gram matrices. -/
theorem potential_jensen {δ : ℝ} (hd : 0 < δ) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (A : Matrix I J ℝ) (G : Ω → Matrix I J ℝ)
    (he : ∑ ω, p ω • (G ω * (G ω)ᵀ) = A * Aᵀ) :
    potential δ A ≤ ∑ ω, p ω * potential δ (G ω) := by
  have hh (ω : Ω) : potential δ A + logPair δ A (G ω * (G ω)ᵀ - A * Aᵀ) ≤
      potential δ (G ω) := by
    have := klein hd A (G ω)
    unfold remainder at this
    linarith
  apply le_trans _ (sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (hh ω) (hp ω)))
  simp only [mul_add, sum_add_distrib, logPair_sub, mul_sub, sum_sub_distrib,
    ← Finset.sum_mul, ht, one_mul]
  simp_rw [← logPair_smul]
  rw [← logPair_finset, he, sub_self, add_zero]

/-- Jensen on column density increments, with no strict positivity needed. -/
theorem weighted_jensen {δ : ℝ} (hd : 0 < δ) {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1) (A : Matrix I J ℝ)
    (d : Ω → J → ℝ) (h0 : ∀ ω j, 0 ≤ 1 + d ω j) {v : J → ℝ}
    (hv : ∀ j, 0 ≤ 1 + v j) (he : ∀ j, ∑ ω, p ω * d ω j = v j) :
    potential δ (weightedColumns A v) ≤
      ∑ ω, p ω * potential δ (weightedColumns A (d ω)) := by
  apply potential_jensen hd hp ht _ (fun ω => weightedColumns A (d ω))
  have hg (b : J → ℝ) (hb : ∀ j, 0 ≤ 1 + b j) :
      weightedColumns A b * (weightedColumns A b)ᵀ = A * Aᵀ + corr A b :=
    sub_eq_iff_eq_add'.mp (weighted_gram A hb)
  ext i j
  rw [hg v hv, Matrix.sum_apply]
  simp only [hg _ (h0 _), Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add,
    sum_add_distrib, ← Finset.sum_mul, ht, one_mul]
  congr 1
  simp only [corr_entry, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← he k, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun ω _ => by ring

/-- Left reweighting, expressed as a matrix with the original column index. -/
def weightedRows (A : Matrix I J ℝ) (d : I → ℝ) := (weightedColumns Aᵀ d)ᵀ

omit [Fintype J] [DecidableEq J] in
theorem weightedRows_entry (A : Matrix I J ℝ) (d : I → ℝ) (i : I) (j : J) :
    weightedRows A d i j = Real.sqrt (1 + d i) * A i j := by
  rw [weightedRows, weightedColumns, transpose_mul, diagonal_transpose, transpose_transpose,
    diagonal_mul]

omit [DecidableEq J] in
theorem weightedRows_sq (A : Matrix I J ℝ) {d : I → ℝ}
    (h : ∀ i, 0 ≤ 1 + d i) (i : I) :
    rowSq (weightedRows A d) i = (1 + d i) * rowSq A i := by
  simp only [rowSq, weightedRows_entry, mul_pow, Real.sq_sqrt (h i), Finset.mul_sum]

variable {q : ℕ} [NeZero q]

def splitDir (x : I → Fin q) (a : Fin q) (i : I) : ℝ :=
  (if a = x i then (q : ℝ) else 0) - 1

omit [DecidableEq I] [Fintype I] [NeZero q] in
theorem split_lower (x : I → Fin q) (a : Fin q) (i : I) :
    0 ≤ 1 + splitDir x a i := by
  rw [splitDir, add_sub_cancel]
  split <;> positivity

omit [DecidableEq I] [Fintype I] [NeZero q] in
theorem split_upper (x : I → Fin q) (a : Fin q) (i : I) :
    1 + splitDir x a i ≤ q := by
  rw [splitDir, add_sub_cancel]
  split <;> simp

omit [DecidableEq I] [Fintype I] in
theorem split_tilt (x : I → Fin q) (σ : Fin q → ℝ)
    (hσ : ∀ a, |σ a| ≤ 1) (hz : ∑ a, σ a = 0)
    (ε : ℝ) (hε : |ε| ≤ 1) (i : I) :
    ∑ a, tilt σ ε a * splitDir x a i = ε * σ (x i) := by
  have ht := (tilt_probability σ hσ hz ε hε).2
  simp only [splitDir, mul_sub, mul_ite, mul_zero, mul_one, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true, ht]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  rw [tilt, Fintype.card_fin, div_mul_cancel₀ _ hq]
  ring

/-- Restricting the rows first, exactly as in §5. -/
def rowChild (A : Matrix I J ℝ) (x : I → Fin q) (a : Fin q) :=
  weightedRows A (splitDir x a)

theorem tilted_bound {δ : ℝ} (hd : 0 < δ) (A : Matrix I J ℝ)
    (x : I → Fin q) (σ : Fin q → ℝ) (hσ : ∀ a, |σ a| ≤ 1) (hz : ∑ a, σ a = 0)
    (ε : ℝ) (hε : |ε| ≤ 1) :
    potential δ A + logPair δ Aᵀ (Aᵀ * diagonal (fun i => ε * σ (x i)) * A) +
      rowHessian δ A (diagonal (fun i => ε * σ (x i))) / 8 ≤
      ∑ a, tilt σ ε a * potential δ (rowChild A x a) := by
  obtain ⟨hp,ht⟩ := tilt_probability σ hσ hz ε hε
  have he (i : I) : |ε * σ (x i)| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hε (hσ (x i)) (abs_nonneg _) zero_le_one
  have hl (i : I) : 0 ≤ 1 + ε * σ (x i) := by linarith [(abs_le.mp (he i)).1]
  have hu (i : I) : 1 + ε * σ (x i) ≤ 2 := by linarith [(abs_le.mp (he i)).2]
  have hh := row_finite_change hd (by norm_num : (1 : ℝ) ≤ 2) A
    (d := fun i => ε * σ (x i)) hl hu
  rw [potential_transpose] at hh
  have hj := weighted_jensen hd hp ht Aᵀ (splitDir x) (split_lower x)
    (v := fun i => ε * σ (x i)) hl (split_tilt x σ hσ hz ε hε)
  simp only [rowChild, weightedRows, potential_transpose]
  linarith only [hh,hj]

/-- Cancellation for the chosen signs, by the pair of tilted laws. -/
theorem row_split {δ : ℝ} (hd : 0 < δ) (A : Matrix I J ℝ)
    (x : I → Fin q) (σ : Fin q → ℝ) (hσ : ∀ a, |σ a| ≤ 1) (hz : ∑ a, σ a = 0) :
    rowHessian δ A (diagonal (fun i => σ (x i))) ≤
      8 * ((∑ a, potential δ (rowChild A x a) / (q : ℝ)) - potential δ A) := by
  have hp := tilted_bound hd A x σ hσ hz 1 (by simp)
  have hn := tilted_bound hd A x σ hσ hz (-1) (by simp)
  let V := Aᵀ * diagonal (fun i => σ (x i)) * A
  have he : Aᵀ * diagonal (fun i => -1 * σ (x i)) * A = (-1 : ℝ) • V := by
    unfold V
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl
  simp only [one_mul] at hp
  unfold rowHessian at *
  rw [he, logPair_smul, hessian_smul] at hn
  have hs : (∑ a, tilt σ 1 a * potential δ (rowChild A x a)) +
      (∑ a, tilt σ (-1) a * potential δ (rowChild A x a)) =
      2 * ∑ a, potential δ (rowChild A x a) / (q : ℝ) := by
    rw [← sum_add_distrib, Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    simp only [tilt, Fintype.card_fin]
    ring
  unfold V at hn
  linarith only [hp,hn,hs]

end Entangled.Spectral
