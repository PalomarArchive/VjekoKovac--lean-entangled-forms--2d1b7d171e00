module

public import Entangled.MixedPolar

/-!
# Conditional increments of the bounded-kernel potential

The same potential can be computed on either Gram matrix. At a fixed
row refinement we need only the conditional first moments of the
neighboring column changes.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {E I J L Ω : Type*} [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [Fintype Ω]

theorem rotated_gram (A : Matrix I J ℝ) :
    let M := rotate A * A * (rotate Aᵀ)ᵀ
    M * Mᵀ = diagonal (spectrumOf A) ∧ Mᵀ * M = diagonal (spectrumOf Aᵀ) := by
  dsimp only
  constructor
  · rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc (rotate A * A), rotate_left, Matrix.mul_one, rotate_diagonal]
  · have hh : (rotate A * A * (rotate Aᵀ)ᵀ)ᵀ = rotate Aᵀ * Aᵀ * (rotate A)ᵀ := by
      rw [transpose_mul, transpose_transpose, transpose_mul, Matrix.mul_assoc]
    rw [hh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (rotate A)ᵀ,
      rotate_left, Matrix.mul_one, Matrix.mul_assoc, ← rotate_diagonal, transpose_mul,
      transpose_transpose]

theorem trace_flip (M : Matrix I J ℝ) {s : I → ℝ} {u : J → ℝ}
    (hs : M * Mᵀ = diagonal s) (hu : Mᵀ * M = diagonal u) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (s i) = ∑ j, f (u j) := by
  have he : diagonal s * M = M * diagonal u := by rw [← hs, ← hu, Matrix.mul_assoc]
  have h (x : ℝ) : f x = f x / x * x := by
    by_cases h0 : x = 0
    · simp [h0, hf]
    · rw [div_mul_cancel₀ _ h0]
  have hr (i : I) : s i = ∑ j, M i j ^ 2 := by
    rw [← diagonal_apply_eq s i, ← hs]
    simp only [Matrix.mul_apply, transpose_apply, sq]
  have hc (j : J) : u j = ∑ i, M i j ^ 2 := by
    rw [← diagonal_apply_eq u j, ← hu]
    simp only [Matrix.mul_apply, transpose_apply, sq]
  calc
    _ = ∑ i, ∑ j, f (s i) / s i * M i j ^ 2 := by
      apply sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, ← hr, ← h]
    _ = ∑ j, ∑ i, f (u j) / u j * M i j ^ 2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      have h' : (diagonal s * M) i j = (M * diagonal u) i j := by rw [he]
      rw [diagonal_mul, mul_diagonal, mul_comm (M i j)] at h'
      by_cases h0 : M i j = 0
      · simp [h0]
      · rw [mul_right_cancel₀ h0 h']
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, ← hc, ← h]

theorem potential_transpose (δ : ℝ) (A : Matrix I J ℝ) : potential δ Aᵀ = potential δ A :=
  (trace_flip _ (rotated_gram A).1 (rotated_gram A).2 (phi δ) (by simp [phi])).symm

omit [Fintype I] [DecidableEq I] in
theorem corr_center (F : Matrix I J ℝ) (p : Ω → ℝ) (d : Ω → J → ℝ)
    (hz : ∀ j, ∑ ω, p ω * d ω j = 0) (i j : I) :
    ∑ ω, p ω * corr F (d ω) i j = 0 := by
  simp only [corr_entry, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  calc
    _ = F i k * F j k * ∑ ω, p ω * d ω k := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [hz, mul_zero]

theorem linear_center {r : I → ℝ} (hr : ∀ i, 0 < r i)
    (δ : ℝ) (A : Matrix I L ℝ) (F : E → Matrix I J ℝ) (s : Finset E)
    (p : Ω → ℝ) (d : Ω → E → J → ℝ)
    (hz : ∀ e ∈ s, ∀ j, ∑ ω, p ω * d ω e j = 0) :
    ∑ ω, p ω * linearTerm δ A r F s (d ω) = 0 := by
  simp only [linearTerm, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro e he
  simp only [word_one hr F he, logPair_sum, hadamard_apply, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  let U := grouped r F (s.erase e) 1
  calc
    _ = logMatrix δ A i j * (U * Uᵀ) i j *
        ∑ ω, p ω * corr (F e) (d ω e) i j := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro ω _
      unfold U
      ring
    _ = 0 := by
      rw [corr_center (F e) p (fun ω => d ω e) (hz e he), mul_zero]

omit [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] in
theorem average_increment {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    {Y : ℝ} {X B H : Ω → ℝ} (hl : ∀ ω, -(B ω) ≤ X ω - Y - H ω)
    (hz : ∑ ω, p ω * H ω = 0) :
    Y ≤ (∑ ω, p ω * X ω) + ∑ ω, p ω * B ω := by
  have h := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (hl ω) (hp ω))
  simp only [mul_neg, mul_sub, sum_neg_distrib, sum_sub_distrib] at h
  rw [hz, ← Finset.sum_mul, ht, one_mul] at h
  linarith

theorem column_expectation {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s : Finset E} (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {δ c : ℝ} (hd : 0 < δ) (hc : 1 ≤ c)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (d : Ω → E → J → ℝ)
    (h0 : ∀ ω e, e ∈ s → ∀ j, 0 ≤ 1 + d ω e j)
    (h1 : ∀ ω e, e ∈ s → ∀ j, 1 + d ω e j ≤ c)
    (hz : ∀ e ∈ s, ∀ j, ∑ ω, p ω * d ω e j = 0) :
    let A := block r F s
    potential δ A ≤ (∑ ω, p ω * potential δ (block r (change F (d ω)) s)) +
      columnConstant c s * logSize δ A * ∑ ω, p ω * edgeCost δ F s (d ω) := by
  dsimp only
  have hh := average_increment hp ht (fun ω => column_lower hr hf hd hc (h0 ω) (h1 ω))
    (linear_center hr δ (block r F s) F s p d hz)
  apply hh.trans_eq
  congr 1
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem column_expectation_two {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} (s t : Finset E) (hf : ∀ e i, rowSq (F e) i ≤ r i ^ 2)
    {δ c : ℝ} (hd : 0 < δ) (hc : 1 ≤ c)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (d : Ω → E → J → ℝ)
    (h0 : ∀ ω e j, 0 ≤ 1 + d ω e j) (h1 : ∀ ω e j, 1 + d ω e j ≤ c)
    (hz : ∀ e j, ∑ ω, p ω * d ω e j = 0) :
    let A := twoBlocks r F s t
    potential δ A ≤ (∑ ω, p ω * potential δ (twoBlocks r (change F (d ω)) s t)) +
      ∑ ω, p ω * (columnConstant c s * logSize δ A * edgeCost δ F s (d ω) +
        columnConstant c t * logSize δ A * edgeCost δ F t (d ω)) := by
  dsimp only
  apply average_increment hp ht (fun ω => column_lower_two hr hf hd hc (h0 ω) (h1 ω))
  simp only [mul_add, sum_add_distrib]
  rw [linear_center hr δ _ F s p d (fun e _ => hz e),
    linear_center hr δ _ F t p d (fun e _ => hz e), add_zero]

end Entangled.Spectral
