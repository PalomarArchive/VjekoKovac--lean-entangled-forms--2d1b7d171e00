module

public import Entangled.MixedTensor

/-!
# Single terms in the expansion over changed columns

The two distinguished directions in the mixed estimate are unrestricted.
All other multipliers are bounded by c in modulus. If they are equal to
one, the result applies to mixed directional coefficients for any pair.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {E I J L : Type*} [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L]

omit [Fintype I] [DecidableEq I] in
theorem grouped_symm (r : I → ℝ) (F : E → Matrix I J ℝ) (s : Finset E)
    (d : E → J → ℝ) : (grouped r F s d * (grouped r F s 1)ᵀ)ᵀ =
      grouped r F s d * (grouped r F s 1)ᵀ := by
  ext i j
  rw [transpose_apply, grouped_cross, grouped_cross]
  apply prod_congr rfl
  intro e _
  rw [mul_comm (r j)]
  have he := corr_symm (F e) (d e)
  rw [← transpose_apply (corr (F e) (d e)) i j, he]

omit [Fintype I] [DecidableEq I] [DecidableEq E] [DecidableEq J] [Fintype J] in
theorem scale_row {N : Type*} [Fintype N] {B : Matrix I N ℝ}
    {c : ℝ} (hc : 0 < c) (hb : ∀ i, rowSq B i ≤ c ^ 2)
    (i : I) : rowSq (c⁻¹ • B) i ≤ 1 := by
  simp only [rowSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  change (c⁻¹ : ℝ) ^ 2 * rowSq B i ≤ 1
  apply (mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _)).trans
  rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]

omit [Fintype I] [DecidableEq I] [DecidableEq E] [DecidableEq J] [Fintype J] in
theorem half_triple {N K : Type*} (r : I → ℝ) (F : Matrix I J ℝ)
    (H : Matrix I K ℝ) (B : Matrix I N ℝ) :
    triple (fun i => 2 * r i) F H B = (1/2 : ℝ) • triple r F H B := by
  ext i j
  simp only [triple, Matrix.smul_apply, smul_eq_mul, of_apply, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- The factor 128 allows up to twice the basic row bound for A. This
covers the direct sum of two star blocks. -/
theorem word_mixed {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s : Finset E} (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {A : Matrix I L ℝ} (ha : ∀ i, rowSq A i ≤ (2 * r i) ^ 2) (hm : dominated (block r F s) A)
    {δ c : ℝ} (hd : 0 < δ) (hc : 1 ≤ c)
    {e f : E} (he : e ∈ s) (hg : f ∈ s) (hne : e ≠ f)
    (d : E → J → ℝ) (hu : ∀ a ∈ (s.erase e).erase f, ∀ j, |d a j| ≤ c) :
    |logPair δ A (word r F s d)| ≤
      128 * c ^ ((s.erase e).erase f).card * logSize δ A *
        Real.sqrt (gramHessian δ (F e) (corr (F e) (d e)) *
          gramHessian δ (F f) (corr (F f) (d f))) := by
  let t := (s.erase e).erase f
  let B := grouped r F t d
  let D := grouped r F t 1
  let C := c ^ t.card
  have hc' : 0 < C := pow_pos (zero_lt_one.trans_le hc) _
  have hs : t ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have ht := fun a (h : a ∈ t) => hf a (hs h)
  have hb : ∀ i, rowSq (C⁻¹ • B) i ≤ 1 :=
    scale_row hc' (grouped_row hr t ht hc hu)
  have hw : ((C⁻¹ • B) * Dᵀ)ᵀ = (C⁻¹ • B) * Dᵀ := by
    rw [Matrix.smul_mul, transpose_smul, show (B * Dᵀ)ᵀ = B * Dᵀ from grouped_symm r F t d]
  have hdom : dominated (triple (fun i => 2 * r i) (F e) (F f) D) A := by
    rw [half_triple]
    exact dominated_half (dominated_congr (triple_gram hr F he hg hne) hm)
  have hfg (a) (h : a ∈ s) (i) : rowSq (F a) i ≤ (2 * r i) ^ 2 :=
    (hf a h i).trans (pow_le_pow_left₀ (hr i).le (by linarith [hr i]) 2)
  have hp := mixed_trace (fun i => show 0 < 2 * r i from mul_pos (by norm_num) (hr i))
    (hfg e he) (hfg f hg) hb (grouped_unit hr t ht) hw ha hdom hd
    (corr_symm (F e) (d e)) (corr_symm (F f) (d f))
  have heq : word r F s d = (4 * C) • (Matrix.of fun i j =>
      corr (F e) (d e) i j * corr (F f) (d f) i j * ((C⁻¹ • B) * Dᵀ) i j /
        (2 * r i * (2 * r j))) := by
    ext i j
    rw [word_two hr F he hg hne, Matrix.smul_apply, of_apply, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    change _ * (B * Dᵀ) i j / _ = _
    have hi := hr i
    have hj := hr j
    field_simp
    norm_num
  rw [heq, logPair_smul, abs_mul, abs_of_pos (by positivity : 0 < 4 * C)]
  apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4 * C)).trans
  change _ ≤ 128 * C * _ * _
  exact le_of_eq (by ring)

/-- Directions for the subset t of altered columns. -/
def chooseDir (d : E → J → ℝ) (t : Finset E) (e : E) : J → ℝ :=
  if e ∈ t then d e else 1

omit [Fintype I] [DecidableEq I] in
theorem word_one {r : I → ℝ} (hr : ∀ i, 0 < r i) (F : E → Matrix I J ℝ)
    {s : Finset E} {e : E} (he : e ∈ s) (d : E → J → ℝ) :
    word r F s (chooseDir d {e}) =
      corr (F e) (d e) ⊙ (grouped r F (s.erase e) 1 * (grouped r F (s.erase e) 1)ᵀ) := by
  ext i j
  rw [word, of_apply, ← mul_prod_erase _ _ he, hadamard_apply, grouped_cross]
  have hi := hr i
  have hj := hr j
  have hh : chooseDir d {e} e = d e := by simp [chooseDir]
  rw [hh]
  have h' : (∏ a ∈ s.erase e, corr (F a) (chooseDir d {e} a) i j / (r i * r j)) =
      (∏ a ∈ s.erase e, corr (F a) ((1 : E → J → ℝ) a) i j / (r i * r j)) := by
    apply prod_congr rfl
    intro a ha
    simp [chooseDir, (mem_erase.mp ha).1]
  rw [h']
  field_simp

theorem word_pure {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s : Finset E} (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {A : Matrix I L ℝ} (hm : dominated (block r F s) A)
    {δ : ℝ} (hd : 0 < δ) {e : E} (he : e ∈ s) (d : E → J → ℝ) :
    0 ≤ gramHessian δ A (word r F s (chooseDir d {e})) ∧
    gramHessian δ A (word r F s (chooseDir d {e})) ≤
      24 * logSize δ A * gramHessian δ (F e) (corr (F e) (d e)) := by
  rw [word_one hr F he]
  have hh := pure_product hd zero_le_one (F e) (grouped r F (s.erase e) 1) A
    (grouped_unit hr _ (fun a h => hf a (mem_erase.mp h).2))
    (dominated_congr (one_gram hr F he) hm) _ (corr_symm (F e) (d e))
  refine ⟨hh.1, hh.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (gramHessian_nonneg hd _ _)
  unfold logSize
  linarith

end Entangled.Spectral
