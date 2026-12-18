module

public import Entangled.MoveLogControl
public import Entangled.MixedResolvent

/-!
# Size and localized logarithm bounds for §4.3

The Hilbert–Schmidt pairings below are estimated by summing first
over the variable free of the factor carrying the weight change.
The potential bound is reused from MixedTree in revision 94c93c1
of this same project.
-/
@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

theorem potential_bounds {δ : ℝ} (hd : 0 < δ) (A : Matrix I J ℝ) :
    0 ≤ potential δ A ∧ potential δ A ≤ logSize δ A * energy A := by
  constructor
  · apply sum_nonneg
    intro i _
    have hh := gap_nonneg hd (le_refl 0) (spectrum_nonneg A i)
    simpa [gap, phi] using hh
  · conv_rhs => rhs; rw [← spectrum_energy A]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    have he := spectrum_nonneg A i
    have hh := Real.log_le_sub_one_of_pos
      (show 0 < 1 + spectrumOf A i / δ from by positivity)
    rw [add_sub_cancel_left, le_div_iff₀ hd] at hh
    have hx := mul_le_mul_of_nonneg_right (spectralLog_le hd A i) he
    unfold spectralLog at hx
    unfold phi
    linarith

omit [DecidableEq I] in
theorem logSize_budget {δ B : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (F : Matrix I J ℝ) (he : energy F ≤ B ^ 2) :
    logSize δ F ≤ (3+2*B^2) * Real.log (2/δ) := by
  have hp := energy_nonneg F
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < δ / 2)
  rw [show δ / 2 = (2 / δ)⁻¹ by rw [inv_div], Real.log_inv, inv_div] at h
  have hh : 1/2 ≤ Real.log (2/δ) := by linarith
  have hmajor : 1 + energy F / δ ≤ 2/δ * (1+B^2) := by
    field_simp
    nlinarith
  have hl := Real.log_le_log (by positivity) hmajor
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + B ^ 2)
  unfold logSize
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg B)]

theorem potential_size {δ B : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (F : Matrix I J ℝ) (he : energy F ≤ B ^ 2) :
    |potential δ F| ≤ (3+2*B^2) * Real.log (2/δ) * energy F := by
  obtain ⟨hl,hu⟩ := potential_bounds hd F
  rw [abs_of_nonneg hl]
  exact hu.trans (mul_le_mul_of_nonneg_right (logSize_budget hd hd' F he) (energy_nonneg _))

/-- The diagonal estimate on the column side follows by applying the
operator bound to a single column. -/
theorem logMatrix_column {δ : ℝ} (hd : 0 < δ) (F : Matrix I J ℝ) (j : J) :
    ∑ i, (logMatrix δ F * F) i j ^ 2 ≤ logSize δ F ^ 2 * ∑ i, F i j ^ 2 := by
  let G : Matrix I Unit ℝ := Matrix.of fun i _ => F i j
  simpa only [energy, Fintype.sum_unique, Matrix.mul_apply, G, of_apply] using
    logMatrix_op F hd G

private theorem abs_pairing {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    {r L B : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hp : ∑ j, p j ^ 2 ≤ L ^ 2 * (r ^ 2 * B))
    (hq : ∑ j, q j ^ 2 ≤ B) :
    ∑ j, |p j| * |q j| ≤ L * B * r := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun j => |p j|) (fun j => |q j|)
  simp only [sq_abs] at h
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp (h.trans ?_)
  exact (mul_le_mul hp hq (by positivity) (by positivity)).trans_eq (by ring)

namespace LogControl

variable {F N : Matrix I J ℝ} {r u : I → ℝ} {s v z : J → ℝ} {B e δ : ℝ}
    (h : LogControl F N r s u v z B e)
include h

omit [DecidableEq I] in
theorem row (i : I) : rowSq F i ≤ r i ^ 2 * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.cols (sq_nonneg _))
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ => by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (h.base i j) 2

omit [DecidableEq I] in
theorem col (j : J) : (∑ i, F i j ^ 2) ≤ s j ^ 2 * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.rows (sq_nonneg _))
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_comm]
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (h.base i j) 2

omit [DecidableEq I] in
theorem size : energy F ≤ B ^ 2 := by
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.rows h.hB)
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => h.row i

theorem row_abs (hd : 0 < δ) {w : J → ℝ} (hw : ∑ j, s j ^ 2 * w j ^ 2 ≤ B) (i : I) :
    ∑ j, |(logMatrix δ F * F) i j| * |s j * w j| ≤ logSize δ F * B * r i :=
  abs_pairing _ _ (h.hr i) (zero_le_one.trans (one_le_logSize hd F)) h.hB
    ((logMatrix_block (dominated_self F) hd i).trans
      (mul_le_mul_of_nonneg_left (h.row i) (sq_nonneg _)))
    (by simpa only [mul_pow] using hw)

theorem col_abs (hd : 0 < δ) (j : J) :
    ∑ i, |(logMatrix δ F * F) i j| * |r i| ≤ logSize δ F * B * s j :=
  abs_pairing _ _ (h.hs j) (zero_le_one.trans (one_le_logSize hd F)) h.hB
    ((logMatrix_column hd F j).trans
      (mul_le_mul_of_nonneg_left (h.col j) (sq_nonneg _))) h.rows

/-- A factor z occurring in the same column as the change of density is
charged to the joint first moment. When the change is on the other side,
the second moment suffices. -/
theorem pairing (hd : 0 < δ) (M : Matrix I J ℝ) (w : J → ℝ)
    (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hM : ∀ i j, |M i j| ≤ (a i + b j) * (r i * s j))
    (hw : ∑ j, s j ^ 2 * w j ^ 2 ≤ B) :
    |∑ i, ∑ j, (logMatrix δ F * F) i j * M i j * w j| ≤
      logSize δ F * B * ((∑ i, a i * r i ^ 2) + ∑ j, b j * s j ^ 2 * |w j|) := by
  let P := logMatrix δ F * F
  let l i j := (a i * r i) * (|P i j| * |s j * w j|)
  let c i j := (b j * s j * |w j|) * (|P i j| * |r i|)
  calc
    _ ≤ ∑ i, ∑ j, (l i j + c i j) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
      rw [abs_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM i j) (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
      unfold l c P
      rw [abs_mul, abs_of_nonneg (h.hr i), abs_of_nonneg (h.hs j)]
      ring
    _ ≤ _ := by
      simp only [sum_add_distrib, mul_add]
      apply add_le_add
      · rw [Finset.mul_sum]
        apply sum_le_sum
        intro i _
        unfold l
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (h.row_abs hd hw i)
          (mul_nonneg (ha i) (h.hr i))).trans_eq ?_
        ring
      · rw [sum_comm, Finset.mul_sum]
        apply sum_le_sum
        intro j _
        unfold c
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (h.col_abs hd j)
          (mul_nonneg (mul_nonneg (hb j) (h.hs j)) (abs_nonneg _))).trans_eq ?_
        ring

theorem plain_pairing (hd : 0 < δ) :
    |hsDot (logMatrix δ F * F) N| ≤ 2 * (logSize δ F * B) * e := by
  have hh := h.pairing hd N 1 u v h.hu h.hv h.dot (by simpa using h.cols)
  simp only [Pi.one_apply, mul_one, abs_one, ← hsDot_sum] at hh
  have hL := zero_le_one.trans (one_le_logSize hd F)
  refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add h.rowCost h.colCost)
    (mul_nonneg hL h.hB)).trans_eq ?_)
  ring

variable [DecidableEq J]

theorem mixed_pairing (hd : 0 < δ) :
    |hsDot (logMatrix δ F * F) (N * diagonal z)| ≤ 2 * (logSize δ F * B) * e := by
  rw [hsDot_sum]
  simp only [mul_diagonal, ← mul_assoc]
  have hL := zero_le_one.trans (one_le_logSize hd F)
  refine (h.pairing hd N z u v h.hu h.hv h.dot h.moment).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h.rowCost h.joint) (mul_nonneg hL h.hB)).trans_eq ?_)
  ring

theorem first_pairing (hd : 0 < δ) :
    |hsDot (logMatrix δ F * F) (F * diagonal z)| ≤ logSize δ F * B ^ 2 := by
  rw [hsDot_sum]
  simp only [mul_diagonal, ← mul_assoc]
  have hL := zero_le_one.trans (one_le_logSize hd F)
  have hh := h.pairing hd F z 1 0 (fun _ => zero_le_one) (fun _ => le_rfl)
    (by simpa using h.base) h.moment
  simp only [Pi.one_apply, Pi.zero_apply, zero_mul, one_mul, sum_const_zero, add_zero] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left h.rows (mul_nonneg hL h.hB)).trans_eq ?_)
  ring

omit [DecidableEq I] [DecidableEq J] in
theorem variation_energy (hvel : ∀ i j, u i + v j ≤ B) :
    energy N ≤ 2 * B ^ 2 * e := by
  calc
    _ ≤ ∑ i, ∑ j, B * ((u i * r i ^ 2) * s j ^ 2 + r i ^ 2 * (v j * s j ^ 2)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have h₀ := add_nonneg (h.hu i) (h.hv j)
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) (h.dot i j) 2
      rw [sq_abs, mul_pow, sq (u i + v j)] at h₁
      refine h₁.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hvel i j) h₀) (sq_nonneg _)).trans_eq ?_)
      ring
    _ = B * ((∑ i, u i * r i ^ 2) * (∑ j, s j ^ 2) +
      (∑ i, r i ^ 2) * (∑ j, v j * s j ^ 2)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, sum_add_distrib, mul_add]
      congr 1 <;> rw [sum_comm]
    _ ≤ _ := by
      have hu := h.hu
      have hv := h.hv
      have hp := h.hB
      have he := h.he
      refine (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul h.rowCost h.cols (by positivity) he)
        (mul_le_mul h.rows h.colCost (sum_nonneg fun j _ => mul_nonneg (hv j) (sq_nonneg _)) hp))
        hp).trans_eq ?_
      ring

end LogControl
end Entangled.Spectral
