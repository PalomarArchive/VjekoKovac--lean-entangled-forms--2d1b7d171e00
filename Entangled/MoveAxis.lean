module

public import Entangled.MoveLogControl
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multiplying column variables and concatenating blocks in §4.3

An axis carries a square root of mass, a nonnegative envelope for its
logarithmic speed, and a measure direction. An enlarged mass majorizes
both the mass and its product with the squared direction. This keeps
the estimates uniform in the number and size of the cells.
-/

@[expose] public noncomputable section
namespace Entangled.Motion
open Finset Matrix

/-- B bounds the enlarged mass. The integral of the speed against
that mass is at most B times the common variation e. -/
structure Axis (D : Type) [Fintype D] (B e : ℝ) where
  r : D → ℝ
  u : D → ℝ
  z : D → ℝ
  ρ : D → ℝ
  hr : ∀ i, 0 ≤ r i
  hu : ∀ i, 0 ≤ u i
  hB : 0 ≤ B
  he : 0 ≤ e
  major : ∀ i, r i ^ 2 ≤ ρ i
  moment : ∀ i, r i ^ 2 * z i ^ 2 ≤ ρ i
  size : ∑ i, ρ i ≤ B
  cost : ∑ i, u i * ρ i ≤ B * e

variable {I J K D : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {B C H e : ℝ}

namespace Axis
variable (a : Axis I B e)

theorem nonneg (i : I) : 0 ≤ a.ρ i := le_trans (sq_nonneg _) (a.major i)

theorem mass : ∑ i, a.r i ^ 2 ≤ B :=
  (sum_le_sum fun i _ => a.major i).trans a.size

theorem second : ∑ i, a.r i ^ 2 * a.z i ^ 2 ≤ B :=
  (sum_le_sum fun i _ => a.moment i).trans a.size

theorem travel : ∑ i, a.u i * a.r i ^ 2 ≤ B * e :=
  (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a.major i) (a.hu i)).trans a.cost

theorem joint : ∑ i, a.u i * a.r i ^ 2 * |a.z i| ≤ B * e := by
  apply le_trans _ a.cost
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (a.hu i)
  rcases le_total |a.z i| 1 with h|h
  · exact (mul_le_of_le_one_right (sq_nonneg _) h).trans (a.major i)
  · exact (mul_le_mul_of_nonneg_left (show |a.z i| ≤ a.z i ^ 2 by
      nlinarith [sq_abs (a.z i)]) (sq_nonneg _)).trans (a.moment i)

/-- A zero direction is used on blocks missing the varied vertex. -/
def off : Axis I B e where
  r := a.r
  u := a.u
  z := fun _ => 0
  ρ := a.ρ
  hr := a.hr
  hu := a.hu
  hB := a.hB
  he := a.he
  major := a.major
  moment := fun i => by simpa using a.nonneg i
  size := a.size
  cost := a.cost

/-- Side-by-side blocks have disjoint column labels. -/
def join (b : Axis J C e) : Axis (I ⊕ J) (B+C) e where
  r := Sum.elim a.r b.r
  u := Sum.elim a.u b.u
  z := Sum.elim a.z b.z
  ρ := Sum.elim a.ρ b.ρ
  hr := by rintro (i|j); exact a.hr i; exact b.hr j
  hu := by rintro (i|j); exact a.hu i; exact b.hu j
  hB := add_nonneg a.hB b.hB
  he := a.he
  major := by rintro (i|j); exact a.major i; exact b.major j
  moment := by rintro (i|j); exact a.moment i; exact b.moment j
  size := by rw [Fintype.sum_sum_type]; exact add_le_add a.size b.size
  cost := by rw [Fintype.sum_sum_type, add_mul]; exact add_le_add a.cost b.cost

section Group
variable {E : Type} [Fintype E] [DecidableEq E] (A : E → Axis D B e)

/-- Exactly one insertion of a logarithmic derivative. -/
theorem insert_cost (_hB : 0 ≤ B) (_he : 0 ≤ e) (i : E) :
    (∑ x : E → D, (A i).u (x i) * ∏ j, (A j).ρ (x j)) ≤ B ^ Fintype.card E * e := by
  let f (j : E) (x : D) := (if j = i then (A j).u x else 1) * (A j).ρ x
  have hn (j : E) (x : D) : 0 ≤ f j x := by
    refine mul_nonneg ?_ ((A j).nonneg x)
    split; exact (A j).hu x; exact zero_le_one
  have hf (j : E) : (∑ x, f j x) ≤ (if j = i then e else 1) * B := by
    by_cases h : j = i
    · simpa only [f, ite_eq_left h, mul_comm e] using (A j).cost
    · simpa only [f, ite_eq_right h, one_mul] using (A j).size
  have hid (x : E → D) :
      (A i).u (x i) * ∏ j, (A j).ρ (x j) = ∏ j, f j (x j) := by
    simp only [f, prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [hid]
  rw [← Fintype.prod_sum]
  refine (prod_le_prod₀ (fun j _ => sum_nonneg fun x _ => hn j x) (fun j _ => hf j)).trans_eq ?_
  rw [prod_mul_distrib, Fintype.prod_ite_eq', prod_const, card_univ, mul_comm]

def groupSize (E : Type) [Fintype E] (B : ℝ) :=
  (Fintype.card E + 1 : ℝ) * B ^ Fintype.card E

/-- Product of column alphabets. Take z equal to one on the coordinates
other than the varied vertex. No division by a cell mass occurs here. -/
def pack (hB : 0 ≤ B) (he : 0 ≤ e) : Axis (E → D) (groupSize E B) e where
  r x := ∏ i, (A i).r (x i)
  u x := ∑ i, (A i).u (x i)
  z x := ∏ i, (A i).z (x i)
  ρ x := ∏ i, (A i).ρ (x i)
  hr x := prod_nonneg fun i _ => (A i).hr _
  hu x := sum_nonneg fun i _ => (A i).hu _
  hB := by unfold groupSize; positivity
  he := he
  major x := by
    rw [← prod_pow]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => (A i).major _
  moment x := by
    rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (A i).moment _
  size := by
    rw [← Fintype.prod_sum]
    refine le_trans (prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => (A i).nonneg j)
      (fun i _ => (A i).size)) ?_
    rw [prod_const, card_univ]
    unfold groupSize
    exact le_mul_of_one_le_left (by positivity) (by simp)
  cost := by
    simp_rw [sum_mul]
    rw [sum_comm]
    refine le_trans (sum_le_sum fun i _ => insert_cost A hB he i) ?_
    rw [sum_const, nsmul_eq_mul, card_univ, groupSize, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simp) (by positivity)

end Group
end Axis
end Entangled.Motion
