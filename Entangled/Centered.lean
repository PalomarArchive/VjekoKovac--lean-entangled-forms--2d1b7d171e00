module

public import Entangled.Targets

@[expose] public section

/-!
# Centering two edge functions on the children of a box

The averaging in this module is the independent uniform average inside a box.
Only the edge marginals of this average will be required for the energy sums.
-/

namespace Entangled
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

/-- An edge misses a selected coordinate. Summation over this one digit
annihilates every function of the two edge digits against the full mask. -/
theorem edge_cancel (G : Graph V E) (P : Set V) (hP : Selected G P)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ) (t : Path V q)
    (e : E) (a : Digit V q → ℂ)
    (ha : ∀ {d d' : Digit V q}, d (G.left e) = d' (G.left e) →
      d (G.right e) = d' (G.right e) → a d = a d') :
    ∑ d, a d * ∏ j, σ t j (d j) = 0 := by
  obtain ⟨i, hi, hne⟩ := Set.not_subset.mp (hP e)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  let ρ := Equiv.funSplitAt i (Fin q)
  rw [← Equiv.sum_comp ρ.symm, Fintype.sum_prod_type_right]
  apply sum_eq_zero
  intro u _
  rcases isEmpty_or_nonempty (Fin q) with h | hq
  · exact sum_of_isEmpty _
  let k₀ := Classical.choice hq
  let d (k : Fin q) := ρ.symm (k, u)
  have heq (k : Fin q) : d k i = k := congrArg Prod.fst (ρ.apply_symm_apply (k, u))
  have hrest (k : Fin q) (j : V) (hj : j ≠ i) : d k j = d k₀ j := by
    have H (l : Fin q) : d l j = u ⟨j,hj⟩ :=
      congrFun (congrArg Prod.snd (ρ.apply_symm_apply (l, u))) ⟨j,hj⟩
    exact (H k).trans (H k₀).symm
  calc
    _ = ∑ k, (a (d k₀) * ∏ j ∈ univ.erase i, σ t j (d k₀ j)) * σ t i k := by
      apply sum_congr rfl
      intro k _
      change a (d k) * (∏ j, σ t j (d k j)) = _
      have hprod : ∏ j ∈ univ.erase i, σ t j (d k j) =
          ∏ j ∈ univ.erase i, σ t j (d k₀ j) :=
        prod_congr rfl fun j hj ↦ congrArg (σ t j) (hrest k j (mem_erase.mp hj).1)
      rw [← prod_erase_mul _ _ (mem_univ i), hprod, heq,
        ha (d := d k) (d' := d k₀) (hrest k _ (Ne.symm hne.1)) (hrest k _ (Ne.symm hne.2)), mul_assoc]
    _ = 0 := by rw [← mul_sum, hs.cancel t i hi, mul_zero]

/-- Both edge functions may be centered at arbitrary constants before
applying Cauchy–Schwarz. This does not require independence between the
digits of the two edges, or that the edges be disjoint. -/
theorem centered_CS (G : Graph V E) (P : Set V) (hP : Selected G P)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ) (t : Path V q)
    (e f : E) (a b : Digit V q → ℂ)
    (ha : ∀ {d d' : Digit V q}, d (G.left e) = d' (G.left e) →
      d (G.right e) = d' (G.right e) → a d = a d')
    (hb : ∀ {d d' : Digit V q}, d (G.left f) = d' (G.left f) →
      d (G.right f) = d' (G.right f) → b d = b d')
    (A B : ℂ) :
    ‖∑ d, (Fintype.card (Digit V q) : ℝ)⁻¹ • (a d * b d * ∏ i, σ t i (d i))‖ ^ 2 ≤
      (∑ d, (Fintype.card (Digit V q) : ℝ)⁻¹ * ‖a d - A‖ ^ 2) *
      (∑ d, (Fintype.card (Digit V q) : ℝ)⁻¹ * ‖b d - B‖ ^ 2) := by
  let m (d : Digit V q) := ∏ i, σ t i (d i)
  have hma : ∑ d, a d * m d = 0 := edge_cancel G P hP σ hs t e a ha
  have hmb : ∑ d, b d * m d = 0 := edge_cancel G P hP σ hs t f b hb
  have hm : ∑ d, m d = 0 := by
    simpa [m] using edge_cancel G P hP σ hs t e (fun _ ↦ 1) (fun _ _ ↦ rfl)
  have center : ∑ d, (a d - A) * (b d - B) * m d = ∑ d, a d * b d * m d := by
    calc
      _ = ∑ d, (a d * b d * m d - B * (a d * m d) - A * (b d * m d) + (A * B) * m d) :=
        sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
          ← mul_sum, hma, hmb, hm]
        ring
  have hnorm : ‖∑ d, a d * b d * m d‖ ≤ ∑ d, ‖a d - A‖ * ‖b d - B‖ := by
    rw [← center]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro d _
    rw [norm_mul, norm_mul]
    apply mul_le_of_le_one_right (by positivity)
    unfold m
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hs.bound t i (d i))
  have hcs := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun d ↦ ‖a d - A‖) (fun d ↦ ‖b d - B‖))
  rw [← smul_sum, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    ← mul_sum, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by ring)

end Entangled
