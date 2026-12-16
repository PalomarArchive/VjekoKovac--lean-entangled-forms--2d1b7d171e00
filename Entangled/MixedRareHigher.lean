module

public import Entangled.MixedRareKernel

/-!
# Products with two or more changed ordinary columns

The proof groups the remaining columns and uses the weighted kernel
bound on the two singled-out factors. Their directions are arbitrary.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {E I J : Type*} [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {r : I → ℝ} {F : E → Matrix I J ℝ}
  {P : Matrix I I ℝ} {m δ c : ℝ} {s : Finset E}

omit [DecidableEq I] in
theorem hsDot_finset {T : Type*} (P : Matrix I I ℝ) (s : Finset T) (A : T → Matrix I I ℝ) :
    hsDot (∑ e ∈ s, A e) P = ∑ e ∈ s, hsDot (A e) P := by
  simp only [hsDot, transpose_sum, Matrix.sum_mul, trace_sum]

omit [DecidableEq E] in
theorem edgeCost_single (hd : 0 < δ) (F : E → Matrix I J ℝ)
    {e : E} (he : e ∈ s) (d : E → J → ℝ) :
    gramHessian δ (F e) (corr (F e) (d e)) ≤ edgeCost δ F s d :=
  single_le_sum (f := fun b => gramHessian δ (F b) (corr (F b) (d b)))
    (fun _ _ => gramHessian_nonneg hd _ _) he

theorem rare_two (hr : ∀ i, 0 < r i) (hd : 0 < δ) (hm : 0 ≤ m) (hp : kernelBound r P δ m)
    (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {e f : E} (he : e ∈ s) (hg : f ∈ s) (hne : e ≠ f)
    (hc : 1 ≤ c) (d : E → J → ℝ) (hu : ∀ a ∈ (s.erase e).erase f, ∀ j, |d a j| ≤ c) :
    |hsDot (word r F s d) P| ≤ 24 * m * c ^ s.card *
      (gramHessian δ (F e) (corr (F e) (d e)) + gramHessian δ (F f) (corr (F f) (d f))) := by
  let t := (s.erase e).erase f
  have ht : t ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have hc' := zero_le_one.trans hc
  have ha (i j : I) : |word r F s d i j| ≤ c ^ s.card *
      (|corr (F e) (d e) i j| * |corr (F f) (d f) i j|) / (r i * r j) := by
    rw [word_two hr F he hg hne d, abs_div, abs_of_pos (mul_pos (hr i) (hr j)),
      abs_mul, abs_mul, mul_comm (c ^ s.card)]
    apply div_le_div_of_nonneg_right _ (mul_pos (hr i) (hr j)).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := fun a (h : a ∈ t) => hf a (ht h)
    apply (row_cross (grouped r F t d) (grouped r F t 1) i j).trans
    have hu' := rowLen_bound (pow_nonneg hc' _) (grouped_row hr t h hc hu i)
    have hv : rowLen (grouped r F t 1) j ≤ 1 :=
      rowLen_bound zero_le_one (by simpa using grouped_unit hr t h j)
    exact (mul_le_of_le_one_right (rowLen_nonneg _ _) hv).trans
      (hu'.trans (pow_le_pow_right₀ hc (card_le_card ht)))
  apply (kernel_pair (P := P) hr (pow_nonneg hc' _) ha).trans
  have h a (h : a ∈ s) := kernel_bound hr hd hm hp (hf a h) (corr_symm (F a) (d a))
  apply (mul_le_mul_of_nonneg_left (add_le_add (h e he) (h f hg)) (pow_nonneg hc' _)).trans
  exact le_of_eq (by ring)

theorem rare_higher (hr : ∀ i, 0 < r i) (hd : 0 < δ) (hm : 0 ≤ m) (hp : kernelBound r P δ m)
    (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (hc : 1 ≤ c) (d : E → J → ℝ) (hu : ∀ a ∈ s, ∀ j, |d a j| ≤ c)
    {t : Finset E} (ht : t ⊆ s) (ht' : 1 < t.card) :
    |hsDot (word r F s (chooseDir d t)) P| ≤ 48 * m * c ^ s.card * edgeCost δ F s d := by
  obtain ⟨e,he,f,hg,hne⟩ := one_lt_card.mp ht'
  have hu' (a) (ha' : a ∈ (s.erase e).erase f) (j) : |chooseDir d t a j| ≤ c := by
    by_cases h : a ∈ t
    · simpa only [chooseDir, ite_eq_left h] using hu a (ht h) j
    · simpa only [chooseDir, ite_eq_right h, Pi.one_apply, abs_one] using hc
  apply (rare_two hr hd hm hp hf (ht he) (ht hg) hne hc _ hu').trans
  have he' : chooseDir d t e = d e := by simp [chooseDir, he]
  have hg' : chooseDir d t f = d f := by simp [chooseDir, hg]
  rw [he', hg']
  have hc' := zero_le_one.trans hc
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (edgeCost_single hd F (ht he) d) (edgeCost_single hd F (ht hg) d))
    (show 0 ≤ 24 * m * c ^ s.card by positivity)).trans
  exact le_of_eq (by ring)

/-- Linear part V of the ordinary Gram matrix change. -/
def rareV (r : I → ℝ) (F : E → Matrix I J ℝ) (s : Finset E) (d : E → J → ℝ) :=
  ∑ e ∈ s, word r F s (chooseDir d {e})

/-- The higher order part W. -/
def rareW (r : I → ℝ) (F : E → Matrix I J ℝ) (s : Finset E) (d : E → J → ℝ) :=
  word r F s (1 + d) - word r F s 1 - rareV r F s d

def rareConst (m c : ℝ) (s : Finset E) : ℝ := 48 * m * 2 ^ s.card * c ^ s.card

theorem rare_high_bound (hr : ∀ i, 0 < r i) (hd : 0 < δ) (hm : 0 ≤ m)
    (hp : kernelBound r P δ m) (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (hc : 1 ≤ c) (d : E → J → ℝ) (hu : ∀ a ∈ s, ∀ j, |d a j| ≤ c) :
    |hsDot (rareW r F s d) P| ≤ rareConst m c s * edgeCost δ F s d := by
  let f (t : Finset E) := hsDot (word r F s (chooseDir d t)) P
  have h0 : chooseDir d ∅ = 1 := by funext e; simp [chooseDir]
  have hsum : hsDot (word r F s (1 + d)) P =
      hsDot (word r F s 1) P + hsDot (rareV r F s d) P +
        ∑ t ∈ s.powerset with 1 < t.card, f t := by
    rw [word_expand, hsDot_finset, low_terms, h0, rareV, hsDot_finset]
  rw [rareW, hsDot_sub, hsDot_sub, hsum, add_sub_right_comm,
    add_sub_cancel_left, add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  let C := 48 * m * c ^ s.card * edgeCost δ F s d
  have hh (t) (ht : t ∈ s.powerset.filter (fun u => 1 < u.card)) : |f t| ≤ C :=
    rare_higher hr hd hm hp hf hc d hu (mem_powerset.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2
  apply (sum_le_card_nsmul _ _ _ hh).trans
  have hx := edgeCost_nonneg hd F s d
  have hc' := zero_le_one.trans hc
  have hp' : 0 ≤ C := by unfold C; positivity
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_le _ _) : (_ : ℝ) ≤ (s.powerset.card : ℝ)) hp').trans
  rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  unfold C rareConst
  exact le_of_eq (by ring)

end Entangled.Spectral
