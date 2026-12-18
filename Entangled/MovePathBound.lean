module

public import Entangled.MovePath

/-!
# Uniform estimates along the distinguished path in §4.3

The identities for the two inverses sum the alternating Schur integrals
without counting the individual terms of a Neumann series. A signed
insertion is charged once against the enlarged Schur sum. No bound on a
single coordinate of the inserted multiplier is required.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J K : Type*}

private def Major (A : Matrix I K ℝ) (r : I → ℝ) (t : K → ℝ) (c : ℝ) :=
  ∀ i k, |A i k| ≤ c * (r i * t k)

namespace Major

variable {A D : Matrix I K ℝ} {S : Matrix I J ℝ} {W : Matrix J K ℝ}
    {r : I → ℝ} {s : J → ℝ} {t : K → ℝ} {c d b l : ℝ}

private theorem raise (h : Major A r t c) (hr : ∀ i, 0 ≤ r i)
    (ht : ∀ k, 0 ≤ t k) (hle : c ≤ d) : Major A r t d :=
  fun i k => (h i k).trans (mul_le_mul_of_nonneg_right hle (mul_nonneg (hr i) (ht k)))

private theorem add (ha : Major A r t c) (hd : Major D r t d) :
    Major (A + D) r t (c+d) := by
  intro i k
  rw [Matrix.add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha i k) (hd i k))

private theorem scale (ha : Major A r t c) (hl : 0 ≤ l) :
    Major (l • A) r t (l*c) := by
  intro i k
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hl, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha i k) hl

private theorem insert [Fintype I] [DecidableEq I] (ha : Major A r t c) (u : I → ℝ) :
    Major (diagonal u * A) (fun i => |u i| * r i) t c := by
  intro i k
  rw [diagonal_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_left (ha i k) (abs_nonneg _)).trans_eq ?_
  ring

private theorem step [Fintype J] (hw : Major W s t c) (ht : ∀ k, 0 ≤ t k)
    (hc : 0 ≤ c) (hs : ∀ i, ∑ j, |S i j| * s j ≤ b * r i) : Major (S * W) r t (b*c) := by
  intro i k
  apply (abs_product _ _ _ _).trans
  refine le_trans (b := (∑ j, |S i j| * s j) * (c * t k)) ?_ ?_
  · rw [Finset.sum_mul]
    refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (hw j k) (abs_nonneg _)).trans_eq ?_
    ring
  · exact (mul_le_mul_of_nonneg_right (hs i) (mul_nonneg hc (ht k))).trans_eq (by ring)

private theorem inverse [Fintype I] [Fintype J] [DecidableEq I]
    (ha : Major A r t c) (ht : ∀ k, 0 ≤ t k) (hc : 0 ≤ c) (hr : ∀ i, 0 < r i)
    (hb : 0 ≤ b) (hS : schurBound S b r s) (hl : 0 < l)
    (hlb : l * b ^ 2 ≤ 1/4) (hsm : small l S) : Major (res l S * A) r t (2*c) := by
  rw [res_eq hsm, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hp := product_row hr hb hS hl hlb hsm
  apply (ha.add ((ha.step ht hc hp).scale hl.le)).raise (fun i => (hr i).le) ht
  linarith only [mul_le_mul_of_nonneg_right hlb hc, hc]

end Major

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {l b : ℝ} {S : Matrix I J ℝ} {C : Matrix I K ℝ} {r : I → ℝ} {s : J → ℝ}
    {t : K → ℝ} {z : I → ℝ} {v : J → ℝ}

/-- The direct term in the inserted optimizer carries the possibly large
multiplier v. All remaining terms integrate v at least once. -/
theorem moveDual_decompose (h : small l Sᵀ) (C : Matrix I K ℝ) (z : I → ℝ) (v : J → ℝ) :
    let W := optimizer l S C
    moveDual l S C z v - diagonal v * W =
      res l Sᵀ * (Sᵀ * (diagonal z * (C + l • (S * W))) +
        l • (Sᵀ * (S * (diagonal v * W)))) := by
  intro W
  let V := diagonal v * W
  have he : res l Sᵀ * V - l • (res l Sᵀ * (Sᵀ * (S * V))) = V := by
    have hh := congrArg (fun Z : Matrix J J ℝ => Z * V) (res_right h)
    simpa only [transpose_transpose, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.one_mul] using hh
  change res l Sᵀ * (_ + V) - V = _
  rw [Matrix.mul_add (res l Sᵀ), Matrix.mul_add (res l Sᵀ), Matrix.mul_smul (res l Sᵀ)]
  change _ - V = _ + l • (res l Sᵀ * (Sᵀ * (S * V)))
  rw [add_sub_assoc]
  congr 1
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact sub_eq_iff_eq_add.mp he)

theorem move_path_bound (hb : 1 ≤ b) (hl : 0 < l) (hlb : l * b ^ 2 ≤ 1 / 4)
    (hr : ∀ i, 0 < r i) (hs : ∀ j, 0 < s j) (ht : ∀ k, 0 ≤ t k)
    (hC : ∀ i k, |C i k| ≤ r i * t k) (hS : schurBound S b r s)
    (hz : ∀ j, ∑ i, |S i j| * (|z i| * r i) ≤ b*s j)
    (hv : ∀ i, ∑ j, |S i j| * (|v j| * s j) ≤ b*r i) :
    MovePath l S C z v r s t (16 * b ^ 2) := by
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hr' := fun i => (hr i).le
  have hs' := fun j => (hs j).le
  have hi := small_of_op (hS.flip.op hs hr hb') hl.le hlb
  have hj : small l Sᵀ := small_of_op (by rw [transpose_transpose]; exact hS.op hr hs hb') hl.le hlb
  have hc : Major C r t 1 := fun i k => by rw [one_mul]; exact hC i k
  have hR : Major (res l S * C) r t 2 := by
    simpa only [mul_one] using hc.inverse ht zero_le_one hr hb' hS hl hlb hi
  let W := optimizer l S C
  have hw : Major W s t (b*2) := hR.step ht (by norm_num) hS.flip.row
  have hsw := hw.step ht (by positivity) hS.row
  have hV : Major (S * (diagonal v * W)) r t (b*(b*2)) :=
    (hw.insert v).step ht (by positivity) hv
  have hZ : Major (Sᵀ * (diagonal z * (C + l • (S * W)))) s t (b*2) := by
    unfold W
    rw [← optimizer_eq hi C]
    exact (hR.insert z).step ht (by norm_num) hz
  have hd : Major (moveDual l S C z v - diagonal v * W) s t (5*b) := by
    rw [moveDual_decompose hj C z v]
    have hq := hZ.add ((hV.step ht (by positivity) hS.flip.row).scale hl.le)
    apply (hq.inverse ht (by positivity) hs hb' hS.flip hl hlb hj).raise hs' ht
    linarith only [mul_le_mul_of_nonneg_right hlb hb']
  have hb2 := mul_le_mul_of_nonneg_left hb hb'
  refine ⟨hw.raise hs' ht (by nlinarith), hsw.raise hr' ht (by nlinarith),
    hd.raise hs' ht (by nlinarith), ?_⟩
  have hsd := (hd.step ht (by positivity) hS.row).add hV
  rw [Matrix.mul_sub, sub_add_cancel] at hsd
  exact hsd.raise hr' ht (by nlinarith)

end Entangled.Spectral
