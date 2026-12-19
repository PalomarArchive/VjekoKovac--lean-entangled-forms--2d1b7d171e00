module

public import Entangled.ShiftChain

/-!
# Separating the row in the heat expression of §6.2

The column sum uses ordered pairs. This is equivalent to collecting
the two coefficients of each unordered pair when the Hessian is
symmetric. Variables outside the star are allowed and carry zero
derivatives. Transversality is needed only for the incident pairs.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Column
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def cross (r : V) (w Q : V → V → ℝ) :=
  ∑ i ∈ univ.erase r, ∑ j ∈ (univ.erase r).erase i, w i j * Q i j

def heat (r : V) (w Q : V → V → ℝ) :=
  (∑ i, Q i i)/2 + ∑ i ∈ univ.erase r, ∑ j ∈ (univ.erase r).erase i, w i j * Q i j

theorem cancel (r : V) (w Q : V → V → ℝ) (hs : ∀ i, Q i r = Q r i)
    (hp : ∀ i, i ≠ r → (w r i + w i r) * Q r i = 0) :
    heat r w Q + (∑ i, Q i i)/2 + (∑ i, (w i i - 1) * Q i i) =
      ∑ i, ∑ j, w i j * Q i j := by
  have hc : (∑ i ∈ univ.erase r, w r i * Q r i) +
      (∑ i ∈ univ.erase r, w i r * Q i r) = 0 := by
    rw [← sum_add_distrib]
    refine sum_eq_zero fun i hi => ?_
    rw [hs, ← add_mul, hp i (mem_erase.mp hi).1]
  have hdiag : (∑ i, (w i i - 1) * Q i i) =
      (∑ i, w i i * Q i i) - ∑ i, Q i i := by
    simp_rw [sub_mul, one_mul, sum_sub_distrib]
  have hrow : (∑ i, ∑ j, w i j * Q i j) =
      w r r * Q r r + (∑ j ∈ univ.erase r, w r j * Q r j) +
      (∑ i ∈ univ.erase r, w i r * Q i r) +
      ∑ i ∈ univ.erase r, ∑ j ∈ univ.erase r, w i j * Q i j := by
    rw [← add_sum_erase _ (fun i => ∑ j, w i j * Q i j) (mem_univ r),
      ← add_sum_erase _ (fun j => w r j * Q r j) (mem_univ r), add_assoc (_ + _) (∑ i ∈ univ.erase r, w i r * Q i r),
      ← sum_add_distrib]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ =>
      (add_sum_erase _ (fun j => w i j * Q i j) (mem_univ r)).symm)
  have hcdiag : (∑ i ∈ univ.erase r, ∑ j ∈ univ.erase r, w i j * Q i j) =
      (∑ i ∈ univ.erase r, w i i * Q i i) +
      ∑ i ∈ univ.erase r, ∑ j ∈ (univ.erase r).erase i, w i j * Q i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => (add_sum_erase _ (fun j => w i j * Q i j) hi).symm
  unfold heat
  rw [hdiag, hrow, hcdiag, ← add_sum_erase _ (fun i => w i i * Q i i) (mem_univ r)]
  linarith only [hc]

theorem heat_le (r : V) (w Q : V → V → ℝ) (hs : ∀ i, Q i r = Q r i)
    (hp : ∀ i, i ≠ r → (w r i + w i r) * Q r i = 0)
    (hd : ∀ i, 0 ≤ (w i i - 1) * Q i i) :
    heat r w Q ≤ (∑ i, ∑ j, w i j * Q i j) - (∑ i, Q i i)/2 := by
  rw [le_sub_iff_add_le, ← cancel r w Q hs hp]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hd i)

/-- The heat expression on a general graph, charging only actual
neighbours and the row to the diagonal. -/
theorem heat_le_graph {D J : Type} [Fintype J] (G : Graph V J) (L : Forms V)
    (ht : Transverse G L) (R : Reference V D) (r : V) (β : ℝ)
    (ha : ∀ i, 1 ≤ R.α i) (Q : V → V → ℝ) (hs : ∀ i, Q i r = Q r i)
    (hq : ∀ i, 0 ≤ Q i i)
    (hz : ∀ i, i ≠ r → ¬ Joined G r i → Q r i = 0 ∧ Q i i = 0)
    (hr : ∃ i, i ≠ r ∧ Joined G r i) :
    heat r (R.velocity L r β) Q ≤ (∑ i, ∑ j, R.velocity L r β i j * Q i j) -
      (∑ i, Q i i)/2 := by
  have hv (i : V) (hi : i ≠ r) (hj : Joined G r i) :=
    R.velocity_pair L r i β hi (Reference.joined_det G L ht hi hj)
  refine heat_le r _ Q hs (fun i hi => ?_) (fun i => ?_)
  · by_cases hj : Joined G r i
    · rw [(hv i hi hj).2.2, zero_mul]
    rw [(hz i hi hj).1, mul_zero]
  · by_cases hi : i = r
    · subst i
      obtain ⟨j,hj,hjr⟩ := hr
      rw [(hv j hj hjr).1]
      exact mul_nonneg (sub_nonneg.mpr (ha r)) (hq r)
    by_cases hj : Joined G r i
    · rw [(hv i hi hj).2.1]
      exact mul_nonneg (sub_nonneg.mpr (ha i)) (hq i)
    rw [(hz i hi hj).2, mul_zero]

theorem diagonal_split (r : V) (w Q : V → V → ℝ) :
    heat r w Q = Q r r / 2 + ((∑ i ∈ univ.erase r, Q i i)/2 + cross r w Q) := by
  rw [heat, ← add_sum_erase _ (fun i => Q i i) (mem_univ r), cross]
  ring

theorem single (r : V) (w Q : V → V → ℝ) (hq : ∀ i, 0 ≤ Q i i)
    (hz : ∀ i j, i ≠ r → j ≠ r → i ≠ j → Q i j = 0) (k : V) :
    Q k k ≤ 2 * heat r w Q := by
  have he : cross r w Q = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    obtain ⟨hji, hj⟩ := mem_erase.mp hj
    rw [hz i j (mem_erase.mp hi).1 (mem_erase.mp hj).1 hji.symm, mul_zero]
  change Q k k ≤ 2 * ((∑ i, Q i i)/2 + cross r w Q)
  rw [he, add_zero, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact single_le_sum (f := fun i => Q i i) (fun i _ => hq i) (mem_univ k)

end Entangled.ContinuousGrid.Column
