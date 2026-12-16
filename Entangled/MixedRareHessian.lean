module

public import Entangled.MixedRareSchur

/-!
# Quadratic coefficients for a star with an exceptional edge

The pure coefficient is zero for each ordinary edge. The formula below
is the pure coefficient for the exceptional edge. The mixed sum allows
any set of ordinary pairs with distinct indices, for example the pairs
i < j in any fixed ordering. All directions here are unrestricted.

These theorems estimate the explicit coefficients in the paper. They
do not assert differentiability of a function of matrix entries.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {E I J K L : Type*} [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype L]
  {r : I → ℝ} {S : Matrix I K ℝ} {F : E → Matrix I J ℝ}
  {l m δ b k M : ℝ} {s : Finset E}

def rarePure (l : ℝ) (S : Matrix I K ℝ) (C : Matrix I L ℝ) (U : Matrix I I ℝ) :=
  2 * l * hsDot (C * Cᵀ) (res l S * U * res l S * U * res l S)

omit [DecidableEq K] in
theorem sandwich_symm (l : ℝ) (S : Matrix I K ℝ) {U : Matrix I I ℝ} (hu : Uᵀ = U) :
    (res l S * U * res l S)ᵀ = res l S * U * res l S := by
  rw [transpose_mul, transpose_mul, res_symm, hu, Matrix.mul_assoc]

omit [DecidableEq K] in
theorem rare_pure (hl : 0 < l) (hb : l * b ≤ 1 / 4) (hs : opSq Sᵀ b)
    (C : Matrix I L ℝ) {U : Matrix I I ℝ} (hu : Uᵀ = U) :
    l * energy (res l S * U * res l S * C) ≤ rarePure l S C U := by
  have he := small_of_op hs hl.le hb
  let A := res l S * U * res l S
  let N := (1 : Matrix I I ℝ) - l • (S * Sᵀ)
  have heq : A * (N * A) = A * U * res l S := by
    have hh : N * A = U * res l S := by
      unfold A N
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, res_left he, Matrix.one_mul]
    rw [hh, Matrix.mul_assoc A U]
  rw [rarePure, ← heq, hsDot_quadratic _ (sandwich_symm l S hu)]
  have hh : (3 / 4 : ℝ) * energy (A * C) ≤ hsDot (A * C) (N * (A * C)) :=
    quadratic_lower hl.le hb hs (A * C)
  change l * energy (A * C) ≤ 2 * l * hsDot (A * C) (N * (A * C))
  linarith only [mul_le_mul_of_nonneg_left hh hl.le, mul_nonneg hl.le (energy_nonneg (A * C))]

theorem rare_ordinary_pair (hr : ∀ i, 0 < r i) (hd : 0 < δ) (hm : 0 ≤ m)
    {P : Matrix I I ℝ} (hp : kernelBound r P δ m)
    (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {e f : E} (he : e ∈ s) (hg : f ∈ s) (hne : e ≠ f) (d : E → J → ℝ) :
    |hsDot (word r F s (chooseDir d {e,f})) P| ≤ 48 * m * edgeCost δ F s d := by
  have hw (a) (ha : a ∈ (s.erase e).erase f) (j : J) : |chooseDir d {e,f} a j| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := mem_erase.mp ha
    simp [chooseDir, h₁, (mem_erase.mp h₂).1]
  have hh := rare_two hr hd hm hp hf he hg hne (le_refl 1) _ hw
  have he' : chooseDir d {e,f} e = d e := by simp [chooseDir]
  have hg' : chooseDir d {e,f} f = d f := by simp [chooseDir]
  rw [he', hg', one_pow, mul_one] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (edgeCost_single hd F he d) hm,
    mul_le_mul_of_nonneg_left (edgeCost_single hd F hg d) hm]

theorem rare_ordinary_sum (hr : ∀ i, 0 < r i) (hd : 0 < δ) (hm : 0 ≤ m)
    {P : Matrix I I ℝ} (hp : kernelBound r P δ m)
    (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (d : E → J → ℝ) {pairs : Finset (E × E)}
    (hpairs : ∀ a ∈ pairs, a.1 ∈ s ∧ a.2 ∈ s ∧ a.1 ≠ a.2) :
    ∑ a ∈ pairs, |hsDot (word r F s (chooseDir d {a.1,a.2})) P| ≤
      pairs.card * (48 * m * edgeCost δ F s d) := by
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun a h => rare_ordinary_pair hr hd hm hp hf
    (hpairs a h).1 (hpairs a h).2.1 (hpairs a h).2.2 d)

theorem rare_exceptional_sum (hr : ∀ i, 0 < r i) (hd : 0 < δ) (hM : 0 ≤ M) (hk : 0 < k)
    (hl : 0 < l) (hl' : l ≤ 1) (hb : l * b ≤ 1 / 4) (hs : opSq Sᵀ b)
    (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (d : E → J → ℝ) (u : K → ℝ) :
    let U := corr S u
    let A := res l S * U * res l S
    M * (∑ e ∈ s, |hsDot (word r F s (chooseDir d {e})) A|) ≤
      rarePure l S (block r F s) U + 8 * M ^ 2 * (s.card + 1) / l * edgeCost δ F s d +
        16 * s.card * (exceptionalConst δ k S * exceptionalCost δ k S u) := by
  dsimp only
  let A := res l S * corr S u * res l S
  obtain ⟨h1,h2,h3⟩ := allocation_bounds hl hl' s
  have hh := rare_single_sum hr (sandwich_symm l S (corr_symm S u)) hM hd h1 h2 hf d
  rw [← mul_assoc, show M ^ 2 / allocation l s * (4 * edgeCost δ F s d) =
    8 * M ^ 2 * (s.card + 1) / l * edgeCost δ F s d from by unfold allocation; field_simp; ring] at hh
  have he := small_of_op hs hl.le hb
  have hu : δ * energy A ≤ 16 * (exceptionalConst δ k S * exceptionalCost δ k S u) := by
    apply (mul_le_mul_of_nonneg_left (sandwich_energy he he (corr S u)) hd.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (exceptional_bound hd hk S u) (by norm_num)
  have hq := rare_pure hl hb hs (block r F s) (corr_symm S u)
  have ha := energy_nonneg (A * block r F s)
  linarith only [hh,hq,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) s.card),
    mul_le_mul_of_nonneg_right h3 ha,mul_nonneg hl.le ha]

/-- The coefficient inequality in the distinguished-edge lemma. The
ordinary pure coefficients disappear because each measure occurs
only linearly in the product Gram matrix. -/
theorem rare_hessian (hr : ∀ i, 0 < r i) (hd : 0 < δ) (hm : 0 ≤ m) (hM : 1 ≤ M)
    (hk : 0 < k) (hl : 0 < l) (hl' : l ≤ 1) (hb : l * b ≤ 1 / 4)
    (hs : opSq Sᵀ b) (hp : kernelBound r (resProduct l S) δ m)
    (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (d : E → J → ℝ) (u : K → ℝ) {pairs : Finset (E × E)}
    (hpairs : ∀ a ∈ pairs, a.1 ∈ s ∧ a.2 ∈ s ∧ a.1 ≠ a.2) :
    let U := corr S u
    let A := res l S * U * res l S
    let Q := rarePure l S (block r F s) U
    0 ≤ Q ∧
    -((8 * M ^ 2 * (s.card + 1) / l + 48 * M * m * pairs.card) * edgeCost δ F s d +
      16 * s.card * (exceptionalConst δ k S * exceptionalCost δ k S u)) ≤
      Q - M * ((∑ e ∈ s, |hsDot (word r F s (chooseDir d {e})) A|) +
        ∑ a ∈ pairs, |hsDot (word r F s (chooseDir d {a.1,a.2})) (resProduct l S)|) := by
  dsimp only
  have hM' := zero_le_one.trans hM
  refine ⟨(mul_nonneg hl.le (energy_nonneg _)).trans
    (rare_pure hl hb hs (block r F s) (corr_symm S u)), ?_⟩
  have h1 := rare_exceptional_sum hr hd hM' hk hl hl' hb hs hf d u
  have h2 := rare_ordinary_sum hr hd hm hp hf d hpairs
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hM']

end Entangled.Spectral
