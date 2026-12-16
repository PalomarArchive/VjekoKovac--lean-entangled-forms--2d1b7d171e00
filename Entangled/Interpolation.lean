module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Discrete interpolation in Section 2

The exponents below are indexed by edges. We start with the summation over tuples
of logarithmic measures. All estimates hold uniformly for arbitrary finite partial
sums, so no support or convergence assumption is implicit in a real-valued sum.
-/

open Finset
noncomputable section

namespace Entangled

variable {E : Type*} [Fintype E]

/-- The finite multilinear Hölder step, allowing arbitrary upper bounds on
the power sums. Its proof uses mathlib's weighted arithmetic-geometric mean. -/
theorem finiteHolder {ι : Type*} (s : Finset ι) (p M : E → ℝ) (A : E → ι → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, (p i)⁻¹ = 1)
    (hA : ∀ i x, 0 ≤ A i x) (hM : ∀ i, ∑ x ∈ s, A i x ^ p i ≤ M i) :
    ∑ x ∈ s, ∏ i, A i x ≤ ∏ i, M i ^ (p i)⁻¹ := by
  have hpow (i : E) (x : ι) := Real.rpow_nonneg (hA i x) (p i)
  have hM₀ (i : E) : 0 ≤ M i := (sum_nonneg fun x _ ↦ hpow i x).trans (hM i)
  by_cases hpos : ∀ i, 0 < M i
  · have hprod : 0 < ∏ i, M i ^ (p i)⁻¹ :=
      prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hpos i) _
    apply (div_le_one hprod).mp
    rw [sum_div]
    calc
      _ ≤ ∑ x ∈ s, ∑ i, (p i)⁻¹ * (A i x ^ p i / M i) := by
        apply sum_le_sum
        intro x _
        refine le_trans (le_of_eq ?_) (Real.geom_mean_le_arith_mean_weighted univ
          (fun i ↦ (p i)⁻¹) (fun i ↦ A i x ^ p i / M i)
          (fun i _ ↦ inv_nonneg.mpr (hp i).le) hs
          (fun i _ ↦ div_nonneg (hpow i x) (hM₀ i)))
        rw [← prod_div_distrib]
        apply prod_congr rfl
        intro i _
        rw [Real.div_rpow (hpow i x) (hM₀ i), Real.rpow_rpow_inv (hA i x) (hp i).ne']
      _ ≤ ∑ i, (p i)⁻¹ := by
        rw [sum_comm]
        apply sum_le_sum
        intro i _
        rw [← mul_sum, ← sum_div]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (hp i).le) ((div_le_one (hpos i)).mpr (hM i))
      _ = 1 := hs
  · obtain ⟨i, hi⟩ := not_forall.mp hpos
    have hz : ∑ x ∈ s, A i x ^ p i = 0 :=
      le_antisymm ((hM i).trans (le_of_not_gt hi)) (sum_nonneg fun x _ ↦ hpow i x)
    refine le_trans (le_of_eq (sum_eq_zero ?_)) (prod_nonneg fun j _ ↦ Real.rpow_nonneg (hM₀ j) _)
    intro x hx
    apply prod_eq_zero (mem_univ i)
    exact (Real.rpow_eq_zero (hA i x) (hp i).ne').mp
      ((sum_eq_zero_iff_of_nonneg fun y _ ↦ hpow i y).mp hz x hx)

private theorem intGeometric (s : Finset ℤ) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    ∑ k ∈ s, r ^ k.natAbs ≤ 2 * (1 - r)⁻¹ := by
  have bound (t : Finset ℤ) (ht : Set.InjOn Int.natAbs ↑t) :
      ∑ k ∈ t, r ^ k.natAbs ≤ (1 - r)⁻¹ := by
    have h := (summable_geometric_of_lt_one h₀ h₁).sum_le_tsum (t.image Int.natAbs)
      (fun n _ ↦ pow_nonneg h₀ n)
    rwa [sum_image ht, tsum_geometric_of_lt_one h₀ h₁] at h
  rw [← sum_filter_add_sum_filter_not s (fun k ↦ 0 ≤ k), two_mul]
  apply add_le_add <;> apply bound <;> intro i hi j hj hij <;>
    simp only [mem_coe, mem_filter] at hi hj <;> omega

private theorem productGeometric (s : Finset (E → ℤ)) {r : ℝ}
    (h₀ : 0 ≤ r) (h₁ : r < 1) :
    ∑ k ∈ s, ∏ i, r ^ (k i).natAbs ≤ (2 * (1 - r)⁻¹) ^ Fintype.card E := by
  classical
  let t (i : E) := s.image (fun k ↦ k i)
  have sub : s ⊆ Fintype.piFinset t := by
    intro k hk
    exact Fintype.mem_piFinset.mpr fun i ↦ mem_image_of_mem _ hk
  calc
    _ ≤ ∑ k ∈ Fintype.piFinset t, ∏ i, r ^ (k i).natAbs :=
      sum_le_sum_of_subset_of_nonneg sub fun k _ _ ↦ prod_nonneg fun _ _ ↦ pow_nonneg h₀ _
    _ = ∏ i, ∑ n ∈ t i, r ^ n.natAbs := (prod_univ_sum t (fun _ n ↦ r ^ n.natAbs)).symm
    _ ≤ ∏ _i : E, 2 * (1 - r)⁻¹ :=
      prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ pow_nonneg h₀ _) (fun i _ ↦ intGeometric (t i) h₀ h₁)
    _ = _ := by rw [prod_const, card_univ]

variable [Nonempty E]

/-- Difference of largest and smallest log-measures. -/
def spread (k : E → ℤ) : ℕ :=
  (univ.sup' univ_nonempty k - univ.inf' univ_nonempty k).toNat

theorem difference_le_spread (k : E → ℤ) (i j : E) : (k i - k j).natAbs ≤ spread k := by
  have hi := le_sup' k (mem_univ i)
  have hj := le_sup' k (mem_univ j)
  have hi' := inf'_le k (mem_univ i)
  have hj' := inf'_le k (mem_univ j)
  unfold spread
  omega

/-- Write each tuple as one coordinate and a vector of differences.
A full copy of the one-dimensional exponential sum is allowed even at the
coordinate whose difference is zero. -/
theorem discreteInterpolationFinite (e₀ : E) (p M : E → ℝ) (A : E → ℤ → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, (p i)⁻¹ = 1)
    (hA : ∀ i n, 0 ≤ A i n) (hM : ∀ i (s : Finset ℤ), ∑ n ∈ s, A i n ^ p i ≤ M i)
    {ε : ℝ} (hε : 0 < ε) (s : Finset (E → ℤ)) :
    ∑ k ∈ s, (2 : ℝ) ^ (-ε * (spread k : ℝ)) * ∏ i, A i (k i) ≤
      (2 * (1 - (2 : ℝ) ^ (-ε / Fintype.card E : ℝ))⁻¹) ^ Fintype.card E *
        ∏ i, M i ^ (p i)⁻¹ := by
  classical
  have hcard : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let r := (2 : ℝ) ^ (-ε / Fintype.card E : ℝ)
  have h₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have h₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (neg_neg_of_pos hε) hcard)
  let d (k : E → ℤ) (i : E) := k i - k e₀
  let W (b : E → ℤ) := ∏ i, r ^ (b i).natAbs
  have hw (k : E → ℤ) : (2 : ℝ) ^ (-ε * (spread k : ℝ)) ≤ W (d k) := by
    calc
      _ = ∏ _i : E, r ^ spread k := by
        rw [prod_const, card_univ]
        unfold r
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        field_simp
      _ ≤ W (d k) := prod_le_prod₀ (fun _ _ ↦ pow_nonneg h₀ _)
        (fun i _ ↦ pow_le_pow_of_le_one h₀ h₁.le (difference_le_spread k i e₀))
  have fiber (b : E → ℤ) :
      ∑ k ∈ s with d k = b, ∏ i, A i (k i) ≤ ∏ i, M i ^ (p i)⁻¹ := by
    apply finiteHolder (ι := E → ℤ) _ p M (fun i k ↦ A i (k i)) hp hs (fun i k ↦ hA i (k i))
    intro i
    let t := s.filter (fun k ↦ d k = b)
    have inj : Set.InjOn (fun k : E → ℤ ↦ k i) ↑t := by
      intro k hk l hl h
      have hd := (mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm
      ext j
      have hi := congrFun hd i
      have hj := congrFun hd j
      change k i = l i at h
      unfold d at hi hj
      omega
    have h := hM i (t.image fun k ↦ k i)
    rwa [sum_image inj] at h
  have hM₀ (i : E) : 0 ≤ M i := by simpa using hM i ∅
  calc
    _ ≤ ∑ k ∈ s, W (d k) * ∏ i, A i (k i) := sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (hw k) (prod_nonneg fun i _ ↦ hA _ _)
    _ = ∑ b ∈ s.image d, W b * ∑ k ∈ s with d k = b, ∏ i, A i (k i) := by
      rw [← sum_fiberwise_of_maps_to (fun _ h ↦ mem_image_of_mem d h)]
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [(mem_filter.mp hk).2]
    _ ≤ ∑ b ∈ s.image d, W b * ∏ i, M i ^ (p i)⁻¹ := sum_le_sum fun b _ ↦
      mul_le_mul_of_nonneg_left (fiber b) (prod_nonneg fun _ _ ↦ pow_nonneg h₀ _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (productGeometric (s.image d) h₀ h₁)
        (prod_nonneg fun i _ ↦ Real.rpow_nonneg (hM₀ i) _)

/-- The discrete summation in Section 2 for arbitrary nonnegative sequences in
their respective ℓᵖ spaces, with an explicit constant and absolute convergence. -/
theorem discreteInterpolation (p : E → ℝ) (A : E → ℤ → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, (p i)⁻¹ = 1)
    (hA : ∀ i n, 0 ≤ A i n) (hM : ∀ i, Summable fun n ↦ A i n ^ p i)
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : E → ℤ ↦ (2 : ℝ) ^ (-ε * (spread k : ℝ)) * ∏ i, A i (k i)) ∧
    ∑' k : E → ℤ, (2 : ℝ) ^ (-ε * (spread k : ℝ)) * ∏ i, A i (k i) ≤
      (2 * (1 - (2 : ℝ) ^ (-ε / Fintype.card E : ℝ))⁻¹) ^ Fintype.card E *
        ∏ i, (∑' n, A i n ^ p i) ^ (p i)⁻¹ := by
  have H := discreteInterpolationFinite (Classical.arbitrary E) p (fun i ↦ ∑' n, A i n ^ p i)
    A hp hs hA (fun i s ↦ (hM i).sum_le_tsum s (fun n _ ↦ Real.rpow_nonneg (hA i n) _)) hε
  have h₀ (k : E → ℤ) : 0 ≤ (2 : ℝ) ^ (-ε * (spread k : ℝ)) * ∏ i, A i (k i) :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (prod_nonneg fun i _ ↦ hA i _)
  exact ⟨summable_of_sum_le h₀ H, Real.tsum_le_of_sum_le h₀ H⟩

/-! ## Grouping the amplitude levels by measures -/

private theorem sumDyadicBelow (s : Finset ℤ) (m : ℤ) (hm : ∀ l ∈ s, l ≤ m) :
    ∑ l ∈ s, (2 : ℝ) ^ l ≤ 2 * 2 ^ m := by
  let d (l : ℤ) := (m - l).toNat
  have inj : Set.InjOn d (↑s : Set ℤ) := by
    intro l hl k hk h
    have := hm l hl
    have := hm k hk
    unfold d at h
    omega
  calc
    _ = ∑ n ∈ s.image d, ((2 : ℝ)⁻¹ ^ n) * 2 ^ m := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro l hl
      have hd : -(d l : ℤ) = l - m := by
        have := hm l hl
        unfold d
        omega
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, hd, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
        div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).sum_le_tsum (s.image d) (fun n _ ↦ by positivity)
      rwa [tsum_geometric_inv_two] at h

/-- A block has comparable measures. Its largest amplitude controls the whole
sum, at cost at most four before raising to the power p. -/
theorem levelBlock (s : Finset ℤ) (n : ℤ → ℝ) {p : ℝ} (hp : 1 ≤ p)
    {a : ℝ} (ha : 0 < a) (hn : ∀ l ∈ s, a ≤ n l ∧ n l ≤ 2 * a) :
    (∑ l ∈ s, (2 : ℝ) ^ l * n l ^ p⁻¹) ^ p ≤
      (4 : ℝ) ^ p * ∑ l ∈ s, ((2 : ℝ) ^ l) ^ p * n l := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h, Real.zero_rpow hp₀.ne']
  let m := s.max' h
  have hm : m ∈ s := s.max'_mem h
  have hpos (l : ℤ) (hl : l ∈ s) : 0 < n l := ha.trans_le (hn l hl).1
  have hpower (l : ℤ) (hl : l ∈ s) : n l ^ p⁻¹ ≤ 2 * n m ^ p⁻¹ := by
    have hle : n l ≤ 2 * n m := (hn l hl).2.trans
      (mul_le_mul_of_nonneg_left (hn m hm).1 zero_le_two)
    refine (Real.rpow_le_rpow (hpos l hl).le hle (inv_nonneg.mpr hp₀.le)).trans ?_
    rw [Real.mul_rpow zero_le_two (hpos m hm).le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le one_le_two
      (inv_le_one_of_one_le₀ hp)) (Real.rpow_nonneg (hpos m hm).le _)
  have hsum : ∑ l ∈ s, (2 : ℝ) ^ l * n l ^ p⁻¹ ≤ 4 * (2 ^ m * n m ^ p⁻¹) := by
    calc
      _ ≤ ∑ l ∈ s, (2 : ℝ) ^ l * (2 * n m ^ p⁻¹) := sum_le_sum fun l hl ↦
        mul_le_mul_of_nonneg_left (hpower l hl) (by positivity)
      _ ≤ (2 * (2 : ℝ) ^ m) * (2 * n m ^ p⁻¹) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sumDyadicBelow s m (fun _ hl ↦ le_max' s _ hl))
          (mul_nonneg zero_le_two (Real.rpow_nonneg (hpos m hm).le _))
      _ = _ := by ring
  have hnonneg : 0 ≤ ∑ l ∈ s, (2 : ℝ) ^ l * n l ^ p⁻¹ := sum_nonneg fun l hl ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (hpos l hl).le _)
  apply (Real.rpow_le_rpow hnonneg hsum hp₀.le).trans
  rw [Real.mul_rpow (by norm_num) (mul_nonneg (by positivity) (Real.rpow_nonneg (hpos m hm).le _)),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg (hpos m hm).le _),
    Real.rpow_inv_rpow (hpos m hm).le hp₀.ne']
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun l ↦ ((2 : ℝ) ^ l) ^ p * n l)
    (fun l hl ↦ mul_nonneg (by positivity) (hpos l hl).le) hm) (by positivity)

/-- The sequence A(k) of Section 2 for a finite set of non-null amplitude
levels, where b(l) is the dyadic index of the measure n(l). -/
def levelSequence (L : Finset ℤ) (n : ℤ → ℝ) (b : ℤ → ℤ) (p : ℝ) (k : ℤ) : ℝ :=
  ∑ l ∈ L with b l = k, (2 : ℝ) ^ l * n l ^ p⁻¹

/-- Uniform power-sum estimate for the sequence A(k) of Section 2. -/
theorem levelSequenceBound (L : Finset ℤ) (n : ℤ → ℝ) (b : ℤ → ℤ)
    {p : ℝ} (hp : 1 ≤ p) (hn : ∀ l ∈ L, (2 : ℝ) ^ b l ≤ n l ∧ n l < 2 ^ (b l + 1))
    (s : Finset ℤ) :
    ∑ k ∈ s, levelSequence L n b p k ^ p ≤
      (4 : ℝ) ^ p * ∑ l ∈ L, ((2 : ℝ) ^ l) ^ p * n l := by
  calc
    _ ≤ ∑ k ∈ s, (4 : ℝ) ^ p * ∑ l ∈ L with b l = k, ((2 : ℝ) ^ l) ^ p * n l := by
      apply sum_le_sum
      intro k _
      apply levelBlock _ n hp (show 0 < (2 : ℝ) ^ k by positivity)
      intro l hl
      obtain ⟨hl', rfl⟩ := mem_filter.mp hl
      refine ⟨(hn l hl').1, (hn l hl').2.le.trans_eq ?_⟩
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    _ ≤ _ := by
      rw [← mul_sum, sum_fiberwise_eq_sum_filter]
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
        (by positivity)
      intro l hl _
      exact mul_nonneg (by positivity) (le_trans (by positivity) (hn l hl).1)

/-- The weighted sum of all amplitude-level contributions, still at finite
truncation, bounded by the product of the discrete lower Lᵖ sums. -/
theorem amplitudeInterpolation [DecidableEq E] (p : E → ℝ)
    (L : E → Finset ℤ) (n : E → ℤ → ℝ) (b : E → ℤ → ℤ)
    (hp : ∀ i, 1 ≤ p i) (hs : ∑ i, (p i)⁻¹ = 1)
    (hn : ∀ i, ∀ l ∈ L i, (2 : ℝ) ^ b i l ≤ n i l ∧ n i l < 2 ^ (b i l + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∑ l ∈ Fintype.piFinset L,
        (2 : ℝ) ^ (-ε * (spread fun i ↦ b i (l i) : ℝ)) *
          ∏ i, (2 : ℝ) ^ (l i) * n i (l i) ^ (p i)⁻¹ ≤
      (2 * (1 - (2 : ℝ) ^ (-ε / Fintype.card E : ℝ))⁻¹) ^ Fintype.card E *
        ∏ i, 4 * (∑ l ∈ L i, ((2 : ℝ) ^ l) ^ p i * n i l) ^ (p i)⁻¹ := by
  classical
  let K (i : E) := (L i).image (b i)
  let B (l : E → ℤ) (i : E) := b i (l i)
  let A (i : E) := levelSequence (L i) (n i) (b i) (p i)
  let M (i : E) := (4 : ℝ) ^ p i * ∑ l ∈ L i, ((2 : ℝ) ^ l) ^ p i * n i l
  let w (k : E → ℤ) := (2 : ℝ) ^ (-ε * (spread k : ℝ))
  have maps (l : E → ℤ) (hl : l ∈ Fintype.piFinset L) : B l ∈ Fintype.piFinset K :=
    Fintype.mem_piFinset.mpr fun i ↦ mem_image_of_mem (b i) (Fintype.mem_piFinset.mp hl i)
  have h₀ (i : E) (l : ℤ) (hl : l ∈ L i) : 0 ≤ n i l :=
    le_trans (by positivity) (hn i l hl).1
  have hA (i : E) (k : ℤ) : 0 ≤ A i k := sum_nonneg fun l hl ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (h₀ i l (mem_filter.mp hl).1) _)
  have hM (i : E) (s : Finset ℤ) : ∑ k ∈ s, A i k ^ p i ≤ M i :=
    levelSequenceBound _ _ _ (hp i) (hn i) s
  have hp₀ (i : E) : 0 < p i := zero_lt_one.trans_le (hp i)
  calc
    _ = ∑ k ∈ Fintype.piFinset K, w k * ∏ i, A i (k i) := by
      rw [← sum_fiberwise_of_maps_to maps]
      apply sum_congr rfl
      intro k _
      have hf : {l ∈ Fintype.piFinset L | B l = k} =
          Fintype.piFinset (fun i ↦ (L i).filter (fun l ↦ b i l = k i)) := by
        ext l
        simp only [mem_filter, Fintype.mem_piFinset, funext_iff, B, forall_and]
      rw [hf]
      unfold A levelSequence
      rw [prod_univ_sum, mul_sum]
      apply sum_congr rfl
      intro l hl
      have heq : B l = k := funext fun i ↦ (mem_filter.mp (Fintype.mem_piFinset.mp hl i)).2
      rw [← heq]
    _ ≤ (2 * (1 - (2 : ℝ) ^ (-ε / Fintype.card E : ℝ))⁻¹) ^ Fintype.card E *
          ∏ i, M i ^ (p i)⁻¹ :=
      discreteInterpolationFinite (Classical.arbitrary E) p M A hp₀ hs hA hM hε _
    _ = _ := by
      congr 1
      apply prod_congr rfl
      intro i _
      unfold M
      rw [Real.mul_rpow (by positivity)
        (sum_nonneg fun l hl ↦ mul_nonneg (by positivity) (h₀ i l hl)),
        Real.rpow_rpow_inv (by norm_num) (hp₀ i).ne']

/-! ## Converting the logarithmic loss to exponential decay -/

/-- The factor n₀ Hᶜ in the restricted estimate, with H = log(4 n*/n₀). -/
def restrictedCost (C : ℝ) (n : E → ℝ) : ℝ :=
  let m := univ.inf' univ_nonempty n
  let M := univ.sup' univ_nonempty n
  m * Real.log (4 * (M / m)) ^ C

private theorem logPowerCost {r C δ : ℝ} (hr : 1 ≤ r) (hC : 0 < C) (hδ : 0 < δ) :
    Real.log (4 * r) ^ C ≤ (4 : ℝ) ^ δ / (δ / C) ^ C * r ^ δ := by
  have hr₀ := zero_lt_one.trans_le hr
  have h := Real.log_le_rpow_div (by positivity : 0 ≤ 4 * r) (div_pos hδ hC)
  apply (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) h hC.le).trans_eq
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ hC.ne', Real.mul_rpow (by norm_num) hr₀.le]
  ring

omit [Nonempty E] in
private theorem geometricLower (n θ : E → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hs : ∑ i, θ i = 1)
    {m : ℝ} (hm : 0 < m) (hn : ∀ i, m ≤ n i)
    (j : E) {u : ℝ} (hu : u ≤ θ j) :
    m * (n j / m) ^ u ≤ ∏ i, n i ^ θ i := by
  classical
  have hr (i : E) : 1 ≤ n i / m := (one_le_div₀ hm).mpr (hn i)
  have heq : ∏ i, (n i / m) ^ θ i = (∏ i, n i ^ θ i) / m := by
    calc
      _ = ∏ i, n i ^ θ i / m ^ θ i := prod_congr rfl fun i _ ↦
        Real.div_rpow (hm.le.trans (hn i)) hm.le (θ i)
      _ = _ := by rw [prod_div_distrib, ← Real.rpow_sum_of_pos hm, hs, Real.rpow_one]
  rw [mul_comm, ← le_div_iff₀ hm, ← heq]
  calc
    _ ≤ (n j / m) ^ θ j := Real.rpow_le_rpow_of_exponent_le (hr j) hu
    _ = ∏ i ∈ ({j} : Finset E), (n i / m) ^ θ i := (prod_singleton _ _).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
      (fun i _ ↦ zero_le_one.trans (Real.one_le_rpow (hr i) (hθ i)))
      (fun i _ _ ↦ Real.one_le_rpow (hr i) (hθ i))

private theorem ratioGain (n : E → ℝ) (k : E → ℤ)
    (hn : ∀ i, (2 : ℝ) ^ k i ≤ n i ∧ n i < 2 ^ (k i + 1))
    {m M ε : ℝ} (hm : 0 < m) (hmin : ∀ i, m ≤ n i) (hmax : ∀ i, n i ≤ M)
    (hε : 0 < ε) :
    (M / m) ^ (-ε) ≤ (2 : ℝ) ^ ε * 2 ^ (-ε * (spread k : ℝ)) := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty k
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty k
  have hji : k j ≤ k i := hi ▸ le_sup' k (mem_univ j)
  have hsp : (spread k : ℝ) = (k i : ℝ) - (k j : ℝ) := by
    unfold spread
    rw [hi, hj, ← Int.cast_sub, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hji)]
  have hratio : (2 : ℝ) ^ ((spread k : ℝ) - 1) ≤ M / m := by
    rw [hsp, sub_sub, ← Int.cast_one (R := ℝ), ← Int.cast_add, Real.rpow_sub zero_lt_two,
      Real.rpow_intCast, Real.rpow_intCast]
    exact div_le_div₀ ((by positivity : (0 : ℝ) ≤ 2 ^ k i).trans
      ((hn i).1.trans (hmax i))) ((hn i).1.trans (hmax i)) hm ((hmin j).trans (hn j).2.le)
  apply (Real.rpow_le_rpow_of_nonpos (by positivity) hratio (neg_nonpos.mpr hε.le)).trans_eq
  rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
  congr 1
  ring

/-- Convert the restricted estimate to a product of power factors with the
exponential spread penalty. The parameter δ is the positive slack between ε
and the smallest reciprocal exponent. -/
theorem restrictedGain (n θ : E → ℝ) (k : E → ℤ)
    (hn : ∀ i, (2 : ℝ) ^ k i ≤ n i ∧ n i < 2 ^ (k i + 1))
    {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ)
    (hθ : ∀ i, ε + δ ≤ θ i) (hs : ∑ i, θ i = 1) :
    restrictedCost C n ≤
      ((4 : ℝ) ^ δ / (δ / C) ^ C * 2 ^ ε) *
        (2 ^ (-ε * (spread k : ℝ)) * ∏ i, n i ^ θ i) := by
  let m := univ.inf' univ_nonempty n
  let M := univ.sup' univ_nonempty n
  let r := M / m
  let D := (4 : ℝ) ^ δ / (δ / C) ^ C
  have hD : 0 < D := by unfold D; positivity
  have hmin (i : E) : m ≤ n i := inf'_le n (mem_univ i)
  have hmax (i : E) : n i ≤ M := le_sup' n (mem_univ i)
  have hn₀ (i : E) : 0 < n i := lt_of_lt_of_le (by positivity) (hn i).1
  have hm : 0 < m := (lt_inf'_iff _).mpr (fun i _ ↦ hn₀ i)
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty n
  have hr : 1 ≤ r := (one_le_div₀ hm).mpr ((hmin j).trans (hmax j))
  have hr₀ := zero_lt_one.trans_le hr
  have hlow : m * r ^ (ε + δ) ≤ ∏ i, n i ^ θ i := by
    unfold r M
    rw [hj]
    exact geometricLower n θ (fun i ↦ (add_pos hε hδ).le.trans (hθ i)) hs hm hmin j (hθ j)
  calc
    _ ≤ m * (D * r ^ δ) := mul_le_mul_of_nonneg_left (logPowerCost hr hC hδ) hm.le
    _ = D * (r ^ (-ε) * (m * r ^ (ε + δ))) := by
      rw [show r ^ δ = r ^ (-ε) * r ^ (ε + δ) by
        rw [← Real.rpow_add hr₀, neg_add_cancel_left]]
      ring
    _ ≤ D * (((2 : ℝ) ^ ε * 2 ^ (-ε * (spread k : ℝ))) * ∏ i, n i ^ θ i) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (ratioGain n k hn hm hmin hmax hε) hlow
          (mul_nonneg hm.le (Real.rpow_nonneg hr₀.le _)) (by positivity)) hD.le
    _ = _ := by unfold D; ring

/-- The full discrete interpolation estimate of Section 2. Level l denotes
the part of a function where 2^l ≤ |F| < 2^(l+1). The level measures n
may vary freely. The bound includes the factor 2^(l+1) from reducing each
level to a function bounded by an indicator. -/
theorem restrictedInterpolation [DecidableEq E] (p : E → ℝ)
    (L : E → Finset ℤ) (n : E → ℤ → ℝ)
    (hp : ∀ i, 1 ≤ p i) (hs : ∑ i, (p i)⁻¹ = 1)
    (hn : ∀ i, ∀ l ∈ L i, 0 < n i l)
    {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ)
    (hθ : ∀ i, ε + δ ≤ (p i)⁻¹) :
    ∑ l ∈ Fintype.piFinset L,
        (∏ i, (2 : ℝ) ^ (l i + 1)) * restrictedCost C (fun i ↦ n i (l i)) ≤
      ((2 : ℝ) ^ Fintype.card E * (4 ^ δ / (δ / C) ^ C * 2 ^ ε)) *
        ((2 * (1 - (2 : ℝ) ^ (-ε / Fintype.card E : ℝ))⁻¹) ^ Fintype.card E *
          ∏ i, 4 * (∑ l ∈ L i, ((2 : ℝ) ^ l) ^ p i * n i l) ^ (p i)⁻¹) := by
  classical
  have hh (i : E) (l : ℤ) :
      ∃ k : ℤ, l ∈ L i → (2 : ℝ) ^ k ≤ n i l ∧ n i l < 2 ^ (k + 1) := by
    by_cases h : l ∈ L i
    · obtain ⟨k, hk⟩ := exists_mem_Ico_zpow (hn i l h) one_lt_two
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose b hb using hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (amplitudeInterpolation p L n b hp hs hb hε) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  have hgain := restrictedGain (fun i ↦ n i (l i)) (fun i ↦ (p i)⁻¹) (fun i ↦ b i (l i))
    (fun i ↦ hb i (l i) (Fintype.mem_piFinset.mp hl i)) hC hε hδ hθ hs
  refine (mul_le_mul_of_nonneg_left hgain (prod_nonneg fun _ _ ↦ by positivity)).trans_eq ?_
  have hd : (∏ i, (2 : ℝ) ^ (l i + 1)) = (∏ i, (2 : ℝ) ^ l i) * 2 ^ Fintype.card E := by
    simp_rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, prod_mul_distrib,
      prod_const, card_univ]
  rw [hd, prod_mul_distrib]
  ring

/-- Uniformity in the number and measures of all non-null amplitude levels,
with only the Hölder exponents and the logarithmic loss as parameters. -/
theorem restrictedInterpolationUniform [DecidableEq E] (p : E → ℝ)
    (hp : ∀ i, 1 < p i) (hs : ∑ i, (p i)⁻¹ = 1) {C : ℝ} (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (L : E → Finset ℤ) (n : E → ℤ → ℝ),
      (∀ i, ∀ l ∈ L i, 0 < n i l) →
      ∑ l ∈ Fintype.piFinset L,
          (∏ i, (2 : ℝ) ^ (l i + 1)) * restrictedCost C (fun i ↦ n i (l i)) ≤
        B * ∏ i, (∑ l ∈ L i, ((2 : ℝ) ^ l) ^ p i * n i l) ^ (p i)⁻¹ := by
  let θ (i : E) := (p i)⁻¹
  let ε := univ.inf' univ_nonempty θ / 2
  have hε : 0 < ε := half_pos ((lt_inf'_iff _).mpr fun i _ ↦
    inv_pos.mpr (zero_lt_one.trans (hp i)))
  have hθ (i : E) : ε + ε ≤ (p i)⁻¹ := by
    unfold ε
    rw [add_halves]
    exact inf'_le θ (mem_univ i)
  have hc : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < 1 - (2 : ℝ) ^ (-ε / Fintype.card E : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (div_neg_of_neg_of_pos (neg_neg_of_pos hε) hc))
  refine ⟨((2 : ℝ) ^ Fintype.card E * (4 ^ ε / (ε / C) ^ C * 2 ^ ε)) *
    (2 * (1 - (2 : ℝ) ^ (-ε / Fintype.card E : ℝ))⁻¹) ^ Fintype.card E *
    4 ^ Fintype.card E, by positivity, ?_⟩
  intro L n hn
  apply (restrictedInterpolation p L n (fun i ↦ (hp i).le) hs hn hC hε hε hθ).trans_eq
  rw [prod_mul_distrib, prod_const, card_univ]
  ring

/-! ## The reduction for functions on finite weighted grids -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Decompose into nonempty dyadic amplitude classes. Only the nonzero
values of F need a class, so the zero input has an empty expansion. -/
private theorem finiteLevels {X : Type*} [Fintype X] (F : X → V)
    (μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {p : ℝ} (hp : 0 < p) :
    ∃ (L : Finset ℤ) (S : ℤ → Finset X) (U : ℤ → X → V),
      (∀ l ∈ L, (S l).Nonempty) ∧
      (∀ l x, ‖U l x‖ ≤ 1) ∧
      (∀ l x, x ∉ S l → U l x = 0) ∧
      F = (∑ l ∈ L, ((2 : ℝ) ^ (l + 1)) • U l) ∧
      (∑ l ∈ L, ((2 : ℝ) ^ l) ^ p * ∑ x ∈ S l, μ x) ≤ ∑ x, ‖F x‖ ^ p * μ x := by
  classical
  have hh (x : X) : ∃ l : ℤ, F x ≠ 0 → (2 : ℝ) ^ l ≤ ‖F x‖ ∧ ‖F x‖ < 2 ^ (l + 1) := by
    by_cases h : F x ≠ 0
    · obtain ⟨l, hl⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr h) one_lt_two
      exact ⟨l, fun _ ↦ hl⟩
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose b hb using hh
  let R := univ.filter (fun x ↦ F x ≠ 0)
  let L := R.image b
  let S (l : ℤ) := R.filter (fun x ↦ b x = l)
  let U (l : ℤ) (x : X) := if x ∈ S l then ((2 : ℝ) ^ (l + 1))⁻¹ • F x else 0
  have hR (x : X) : x ∈ R ↔ F x ≠ 0 := by simp [R]
  refine ⟨L, S, U, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
    exact ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  · intro l x
    unfold U
    split
    next hx =>
      have h := mem_filter.mp hx
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← h.2, inv_mul_le_iff₀ (by positivity),
        mul_one]
      exact (hb x ((hR x).mp h.1)).2.le
    next => simp
  · intro l x hx
    simp [U, hx]
  · funext x
    rw [Finset.sum_apply]
    by_cases h : F x = 0
    · simp [Pi.smul_apply, U, h]
    · have hxr := (hR x).mpr h
      rw [sum_eq_single_of_mem (b x) (mem_image_of_mem _ hxr)]
      · have hb' : x ∈ S (b x) := mem_filter.mpr ⟨hxr, rfl⟩
        rw [Pi.smul_apply, show U (b x) x = _ from ite_eq_left hb', smul_inv_smul₀ (by positivity)]
      · intro l _ hl
        have hxl : x ∉ S l := fun hx ↦ hl (mem_filter.mp hx).2.symm
        simp [Pi.smul_apply, U, hxl]
  · calc
      _ ≤ ∑ l ∈ L, ∑ x ∈ S l, ‖F x‖ ^ p * μ x := by
        apply sum_le_sum
        intro l _
        rw [mul_sum]
        apply sum_le_sum
        intro x hx
        have h := mem_filter.mp hx
        rw [← h.2]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (hb x ((hR x).mp h.1)).1 hp.le) (hμ x).le
      _ = ∑ x ∈ R, ‖F x‖ ^ p * μ x :=
        sum_fiberwise_of_maps_to (fun _ hx ↦ mem_image_of_mem b hx) _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun x _ _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hμ x).le

/-- Restricted-to-strong type on every finite weighted grid. The input values
may, in particular, be real or complex. The target seminorm can represent the
weighted sum or integral of absolute local forms. The only analytic hypothesis
on T is the indicator estimate with the logarithmic loss of Section 2.
The factor A can contain all graph, geometry and shift constants. -/
theorem finiteRestrictedToStrong (p : E → ℝ) (hp : ∀ i, 1 < p i)
    (hs : ∑ i, (p i)⁻¹ = 1) {C : ℝ} (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (X : E → Type*) [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ),
      (∀ i x, 0 < μ i x) →
      ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W],
      ∀ (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
        (T : MultilinearMap ℝ (fun i ↦ X i → W) Y) (A : ℝ), 0 ≤ A →
      (∀ (S : ∀ i, Finset (X i)), (∀ i, (S i).Nonempty) →
        ∀ (U : ∀ i, X i → W), (∀ i x, ‖U i x‖ ≤ 1) →
        (∀ i x, x ∉ S i → U i x = 0) →
        ‖T U‖ ≤ A * restrictedCost C (fun i ↦ ∑ x ∈ S i, μ i x)) →
      ∀ F : ∀ i, X i → W,
        ‖T F‖ ≤ A * B * ∏ i, (∑ x, ‖F i x‖ ^ p i * μ i x) ^ (p i)⁻¹ := by
  classical
  obtain ⟨B, hB, hbound⟩ := restrictedInterpolationUniform p hp hs hC
  refine ⟨B, hB, ?_⟩
  intro X _ μ hμ W _ _ Y _ _ T A hA hT F
  have hp₀ (i : E) := zero_lt_one.trans (hp i)
  choose L S U H using fun i ↦ finiteLevels (F i) (μ i) (hμ i) (hp₀ i)
  let n (i : E) (l : ℤ) := ∑ x ∈ S i l, μ i x
  have hn (i : E) (l : ℤ) (hl : l ∈ L i) : 0 < n i l :=
    sum_pos (fun x _ ↦ hμ i x) ((H i).1 l hl)
  let G (i : E) (l : ℤ) := ((2 : ℝ) ^ (l + 1)) • U i l
  have hexp : T F = ∑ l ∈ Fintype.piFinset L, T (fun i ↦ G i (l i)) :=
    (congrArg T (funext fun i ↦ (H i).2.2.2.1)).trans (T.map_sum_finset G L)
  rw [hexp]
  calc
    _ ≤ ∑ l ∈ Fintype.piFinset L, ‖T (fun i ↦ G i (l i))‖ := norm_sum_le _ _
    _ ≤ A * ∑ l ∈ Fintype.piFinset L, (∏ i, (2 : ℝ) ^ (l i + 1)) *
          restrictedCost C (fun i ↦ n i (l i)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro l hl
      have h := hT (fun i ↦ S i (l i))
        (fun i ↦ (H i).1 (l i) (Fintype.mem_piFinset.mp hl i)) (fun i ↦ U i (l i))
        (fun i ↦ (H i).2.1 (l i)) (fun i ↦ (H i).2.2.1 (l i))
      unfold G
      rw [T.map_smul_univ, norm_smul, Real.norm_of_nonneg
        (prod_nonneg fun i _ ↦ by positivity), mul_left_comm A]
      exact mul_le_mul_of_nonneg_left h (prod_nonneg fun _ _ ↦ by positivity)
    _ ≤ A * (B * ∏ i, (∑ l ∈ L i, ((2 : ℝ) ^ l) ^ p i * n i l) ^ (p i)⁻¹) :=
      mul_le_mul_of_nonneg_left (hbound L n hn) hA
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hB.le)
      have h₀ (i : E) : 0 ≤ ∑ l ∈ L i, ((2 : ℝ) ^ l) ^ p i * n i l :=
        sum_nonneg fun l hl ↦ mul_nonneg (by positivity) (hn i l hl).le
      exact prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (h₀ i) _) (fun i _ ↦
        Real.rpow_le_rpow (h₀ i) (H i).2.2.2.2 (inv_nonneg.mpr (hp₀ i).le))

end Entangled
