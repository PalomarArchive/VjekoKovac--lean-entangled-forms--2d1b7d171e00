module

public import Entangled.MixedWord

/-!
# The finite column increment in the product lemma

Each subset in the product expansion has one exact coefficient. The
empty subset and all singleton subsets are removed before estimating the
sum. Every other coefficient is charged to two of its changed edges.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {E I J L : Type*} [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L]

omit [Fintype I] [DecidableEq I] in
theorem word_expand (r : I → ℝ) (F : E → Matrix I J ℝ) (s : Finset E)
    (d : E → J → ℝ) :
    word r F s (1 + d) = ∑ t ∈ s.powerset, word r F s (chooseDir d t) := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [word, of_apply, Pi.add_apply, Pi.one_apply, corr_add,
    Matrix.add_apply, add_div, add_comm ((corr _ 1) _ _ / _)]
  rw [prod_add, Finset.mul_sum]
  apply sum_congr rfl
  intro t ht
  have hh : t ⊆ s := mem_powerset.mp ht
  have h (e : E) :
      corr (F e) (chooseDir d t e) i j / (r i * r j) =
        if e ∈ t then corr (F e) (d e) i j / (r i * r j)
        else corr (F e) 1 i j / (r i * r j) := by
    by_cases h : e ∈ t <;> simp only [chooseDir, h, ite_true, ite_false]
  simp only [h, prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff,
    inter_eq_right.mpr hh]

theorem low_terms (s : Finset E) (f : Finset E → ℝ) :
    ∑ t ∈ s.powerset, f t = f ∅ + (∑ e ∈ s, f {e}) +
      ∑ t ∈ s.powerset with 1 < t.card, f t := by
  have h0 := sum_filter_add_sum_filter_not s.powerset (fun t => t.card = 0) f
  have h1 := sum_filter_add_sum_filter_not
    (s.powerset.filter fun t => ¬ t.card = 0) (fun t => t.card = 1) f
  have eq1 : (s.powerset.filter fun t => ¬ t.card = 0).filter (fun t => t.card = 1) =
      powersetCard 1 s := by
    ext t
    simp only [mem_filter, powersetCard_eq_filter]
    by_cases h : t ∈ s.powerset <;> simp only [h, true_and, false_and]; omega
  have eq2 : (s.powerset.filter fun t => ¬ t.card = 0).filter (fun t => ¬ t.card = 1) =
      s.powerset.filter (fun t => 1 < t.card) := by
    ext t
    simp only [mem_filter]
    by_cases h : t ∈ s.powerset <;> simp only [h, true_and, false_and]; omega
  rw [← h0, ← h1, eq1, eq2, ← powersetCard_eq_filter, powersetCard_zero,
    sum_singleton, powersetCard_one, sum_map, ← add_assoc]
  rfl

theorem logPair_finset {T : Type*} (δ : ℝ) (A : Matrix I L ℝ) (s : Finset T)
    (M : T → Matrix I I ℝ) :
    logPair δ A (∑ t ∈ s, M t) = ∑ t ∈ s, logPair δ A (M t) := by
  simp only [logPair, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
  rw [sum_comm]

theorem logPair_sub (δ : ℝ) (A : Matrix I L ℝ) (V W : Matrix I I ℝ) :
    logPair δ A (V - W) = logPair δ A V - logPair δ A W := by
  simp only [logPair, Matrix.sub_mul, Matrix.sub_apply, mul_sub, sum_sub_distrib]

theorem logPair_add (δ : ℝ) (A : Matrix I L ℝ) (V W : Matrix I I ℝ) :
    logPair δ A (V + W) = logPair δ A V + logPair δ A W := by
  simp only [logPair, Matrix.add_mul, Matrix.add_apply, mul_add, sum_add_distrib]

/-- First-order contribution of one block in the concatenation. -/
def linearTerm (δ : ℝ) (A : Matrix I L ℝ) (r : I → ℝ) (F : E → Matrix I J ℝ)
    (s : Finset E) (d : E → J → ℝ) : ℝ :=
  ∑ e ∈ s, logPair δ A (word r F s (chooseDir d {e}))

/-- Sum of the single-edge Hessians B_i. -/
def edgeCost (δ : ℝ) (F : E → Matrix I J ℝ) (s : Finset E) (d : E → J → ℝ) : ℝ :=
  ∑ e ∈ s, gramHessian δ (F e) (corr (F e) (d e))

def columnConstant (c : ℝ) (s : Finset E) : ℝ := 128 * 2 ^ s.card * c ^ s.card

omit [DecidableEq E] in
theorem edgeCost_nonneg {δ : ℝ} (hd : 0 < δ) (F : E → Matrix I J ℝ)
    (s : Finset E) (d : E → J → ℝ) : 0 ≤ edgeCost δ F s d :=
  sum_nonneg fun _ _ => gramHessian_nonneg hd _ _

omit [DecidableEq E] in
theorem edgeCost_pair {δ : ℝ} (hd : 0 < δ) (F : E → Matrix I J ℝ)
    {s : Finset E} {e f : E} (he : e ∈ s) (hf : f ∈ s) (d : E → J → ℝ) :
    Real.sqrt (gramHessian δ (F e) (corr (F e) (d e)) *
      gramHessian δ (F f) (corr (F f) (d f))) ≤ edgeCost δ F s d := by
  refine Real.sqrt_le_iff.mpr ⟨edgeCost_nonneg hd F s d, ?_⟩
  have h (a) (ha : a ∈ s) : gramHessian δ (F a) (corr (F a) (d a)) ≤ edgeCost δ F s d :=
    single_le_sum (f := fun b => gramHessian δ (F b) (corr (F b) (d b))) (fun b _ => gramHessian_nonneg hd (F b) (corr (F b) (d b))) ha
  rw [sq]
  exact mul_le_mul (h e he) (h f hf) (gramHessian_nonneg hd _ _) (edgeCost_nonneg hd F s d)

theorem higher_bound {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s : Finset E} (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {A : Matrix I L ℝ} (ha : ∀ i, rowSq A i ≤ (2 * r i) ^ 2) (hm : dominated (block r F s) A)
    {δ c : ℝ} (hd : 0 < δ) (hc : 1 ≤ c) (d : E → J → ℝ)
    (hu : ∀ a ∈ s, ∀ j, |d a j| ≤ c)
    {t : Finset E} (ht : t ⊆ s) (ht' : 1 < t.card) :
    |logPair δ A (word r F s (chooseDir d t))| ≤
      128 * c ^ s.card * logSize δ A * edgeCost δ F s d := by
  obtain ⟨e,he,f,hg,hne⟩ := one_lt_card.mp ht'
  have hu' (a) (ha' : a ∈ (s.erase e).erase f) (j) : |chooseDir d t a j| ≤ c := by
    by_cases h : a ∈ t
    · simpa only [chooseDir, ite_eq_left h] using hu a (ht h) j
    · simpa only [chooseDir, ite_eq_right h, Pi.one_apply, abs_one] using hc
  apply (word_mixed hr hf ha hm hd hc (ht he) (ht hg) hne _ hu').trans
  have he' : chooseDir d t e = d e := by simp [chooseDir, he]
  have hg' : chooseDir d t f = d f := by simp [chooseDir, hg]
  rw [he', hg']
  have hl := zero_le_one.trans (one_le_logSize hd A)
  have hc' := zero_le_one.trans hc
  refine mul_le_mul ?_ (edgeCost_pair hd F (ht he) (ht hg) d)
    (Real.sqrt_nonneg _) (by positivity)
  have hcard := card_le_card (show (s.erase e).erase f ⊆ s from
    (erase_subset _ _).trans (erase_subset _ _))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hcard) (by norm_num)) hl

/-- All higher-order terms of a block together. -/
theorem column_pairing {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s : Finset E} (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {A : Matrix I L ℝ} (ha : ∀ i, rowSq A i ≤ (2 * r i) ^ 2) (hm : dominated (block r F s) A)
    {δ c : ℝ} (hd : 0 < δ) (hc : 1 ≤ c) (d : E → J → ℝ)
    (hu : ∀ a ∈ s, ∀ j, |d a j| ≤ c) :
    |logPair δ A (word r F s (1 + d) - word r F s 1) - linearTerm δ A r F s d| ≤
      columnConstant c s * logSize δ A * edgeCost δ F s d := by
  let f (t : Finset E) := logPair δ A (word r F s (chooseDir d t))
  have h0 : chooseDir d ∅ = 1 := by funext e; simp [chooseDir]
  have hsum : logPair δ A (word r F s (1 + d)) =
      logPair δ A (word r F s 1) + linearTerm δ A r F s d +
        ∑ t ∈ s.powerset with 1 < t.card, f t := by
    rw [word_expand, logPair_finset, low_terms, h0]
    rfl
  rw [logPair_sub, hsum, add_sub_right_comm, add_sub_cancel_left, add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  let C := 128 * c ^ s.card * logSize δ A * edgeCost δ F s d
  have hh (t) (ht : t ∈ s.powerset.filter (fun u => 1 < u.card)) : |f t| ≤ C :=
    higher_bound hr hf ha hm hd hc d hu (mem_powerset.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2
  apply (sum_le_card_nsmul _ _ _ hh).trans
  have hl := zero_le_one.trans (one_le_logSize hd A)
  have hx := edgeCost_nonneg hd F s d
  have hc' := zero_le_one.trans hc
  have hp : 0 ≤ C := by unfold C; positivity
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_le _ _) : (_ : ℝ) ≤ (s.powerset.card : ℝ)) hp).trans
  rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  unfold C columnConstant
  exact le_of_eq (by ring)

/-- The actual new edge matrices for a simultaneous change of all the
column measures, including densities that vanish. -/
def change (F : E → Matrix I J ℝ) (d : E → J → ℝ) (e : E) :=
  weightedColumns (F e) (d e)

omit [Fintype I] [DecidableEq I] in
theorem changed_gram (r : I → ℝ) (F : E → Matrix I J ℝ) (s : Finset E)
    {d : E → J → ℝ} (hd : ∀ e ∈ s, ∀ j, 0 ≤ 1 + d e j) :
    block r (change F d) s * (block r (change F d) s)ᵀ = word r F s (1 + d) := by
  rw [block_gram]
  ext i j
  simp only [word, of_apply, Pi.one_apply, Pi.add_apply]
  congr 1
  apply prod_congr rfl
  intro e he
  rw [corr_one, change, corr_add, corr_one]
  have h := weighted_gram (F e) (hd e he)
  rw [sub_eq_iff_eq_add'] at h
  rw [h]
  rfl

omit [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem finite_density_bound {x c : ℝ} (hc : 1 ≤ c) (h0 : 0 ≤ 1 + x) (h1 : 1 + x ≤ c) :
    |x| ≤ c := abs_le.mpr ⟨by linarith, by linarith⟩

/-- The finite-change part of the product lemma, for one block. The
subtracted linear term uses the unperturbed logarithm. -/
theorem column_lower {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s : Finset E} (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {δ c : ℝ} (hd : 0 < δ) (hc : 1 ≤ c) {d : E → J → ℝ}
    (h0 : ∀ e ∈ s, ∀ j, 0 ≤ 1 + d e j) (h1 : ∀ e ∈ s, ∀ j, 1 + d e j ≤ c) :
    let A := block r F s
    let A' := block r (change F d) s;
    -(columnConstant c s * logSize δ A * edgeCost δ F s d) ≤
      potential δ A' - potential δ A - linearTerm δ A r F s d := by
  dsimp only
  have ha (i : I) : rowSq (block r F s) i ≤ (2 * r i) ^ 2 :=
    (block_row hr s hf i).trans (pow_le_pow_left₀ (hr i).le (by linarith [hr i]) 2)
  have he := (abs_le.mp (column_pairing hr hf ha (dominated_self _) hd hc d
    (fun e h j => finite_density_bound hc (h0 e h j) (h1 e h j)))).1
  have hh := klein hd (block r F s) (block r (change F d) s)
  rw [remainder, changed_gram r F s h0, block_gram] at hh
  linarith only [he, hh]

/-- Concatenation of two groups of incident edges. -/
def twoBlocks (r : I → ℝ) (F : E → Matrix I J ℝ) (s t : Finset E) :=
  fromCols (block r F s) (block r F t)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem twoBlocks_row {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s t : Finset E}
    (hs : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    (ht : ∀ e ∈ t, ∀ i, rowSq (F e) i ≤ r i ^ 2) (i : I) :
    rowSq (twoBlocks r F s t) i ≤ (2 * r i) ^ 2 := by
  rw [rowSq, twoBlocks, Fintype.sum_sum_type]
  change rowSq (block r F s) i + rowSq (block r F t) i ≤ _
  nlinarith [block_row hr s hs i, block_row hr t ht i, sq_nonneg (r i)]

/-- The corresponding estimate for a concatenation. Disjointness of the
two groups is unnecessary when their two energy costs are counted separately. -/
theorem column_lower_two {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s t : Finset E}
    (hf : ∀ e, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {δ c : ℝ} (hd : 0 < δ) (hc : 1 ≤ c) {d : E → J → ℝ}
    (h0 : ∀ e j, 0 ≤ 1 + d e j) (h1 : ∀ e j, 1 + d e j ≤ c) :
    let A := twoBlocks r F s t
    let A' := twoBlocks r (change F d) s t;
    -(columnConstant c s * logSize δ A * edgeCost δ F s d +
      columnConstant c t * logSize δ A * edgeCost δ F t d) ≤
      potential δ A' - potential δ A -
        (linearTerm δ A r F s d + linearTerm δ A r F t d) := by
  dsimp only
  have hs := fun e (_ : e ∈ s) => hf e
  have ht := fun e (_ : e ∈ t) => hf e
  have ha := twoBlocks_row hr hs ht
  have hu := fun e j => finite_density_bound hc (h0 e j) (h1 e j)
  have he := (abs_le.mp (column_pairing hr hs ha (dominated_block _ _) hd hc d
    (fun e _ => hu e))).1
  have he' := (abs_le.mp (column_pairing hr ht ha (dominated_right _ _) hd hc d
    (fun e _ => hu e))).1
  let A := twoBlocks r F s t
  let A' := twoBlocks r (change F d) s t
  have heq : A' * A'ᵀ - A * Aᵀ = (word r F s (1 + d) - word r F s 1) +
      (word r F t (1 + d) - word r F t 1) := by
    unfold A A' twoBlocks
    rw [transpose_fromCols, transpose_fromCols, fromCols_mul_fromRows,
      fromCols_mul_fromRows, changed_gram r F s (fun e _ => h0 e),
      changed_gram r F t (fun e _ => h0 e), block_gram, block_gram, add_sub_add_comm]
  have hh := klein hd A A'
  rw [remainder, heq, logPair_add] at hh
  unfold A A' at hh
  linarith only [he, he', hh]

end Entangled.Spectral
