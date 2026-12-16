module

public import Entangled.Atom

/-!
# Extracting free coordinates of a finite graph sum

Exchanging an assignment coordinate with a fresh letter is a bijection.
Consequently averaging over the fresh letter leaves the full sum unchanged.
The extraction identities require no positivity of the original atom masses.
-/

@[expose] public noncomputable section
namespace Entangled.Atom
open Function Finset

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [Nonempty D]
variable {K : Type*} [Field K] [CharZero K]

private def exchange (r : V) : ((V → D) × D) ≃ ((V → D) × D) where
  toFun p := (update p.1 r p.2, p.1 r)
  invFun p := (update p.1 r p.2, p.1 r)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem split_one (r : V) (f : (V → D) → K) :
    (∑ x, f x) = (Fintype.card D : K)⁻¹ * ∑ x, ∑ a, f (update x r a) := by
  have he := (exchange (D := D) r).sum_comp (fun p ↦ f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  change (∑ x, ∑ a, f (update x r a)) = ∑ x, ∑ _ : D, f x at he
  rw [he]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  exact (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _).symm

/-- Two successive extractions, valid even when the coordinates coincide. -/
theorem split_two_field (r s : V) (f : (V → D) → K) :
    (∑ x, f x) = (Fintype.card D : K)⁻¹ ^ 2 *
      ∑ x, ∑ a, ∑ b, f (update (update x r a) s b) := by
  rw [split_one s f, split_one r (fun x ↦ ∑ b, f (update x s b)), sq, mul_assoc]

/-- Three successive extractions, valid even when some coordinates coincide. -/
theorem split_three_field (r s t : V) (f : (V → D) → K) :
    (∑ x, f x) = (Fintype.card D : K)⁻¹ ^ 3 *
      ∑ x, ∑ a, ∑ b, ∑ c, f (update (update (update x r a) s b) t c) := by
  rw [split_one t f, split_two_field r s (fun x ↦ ∑ c, f (update x t c)), pow_succ' _ 2,
    mul_assoc]

/-- Extraction for a pair of nonadjacent selected vertices. -/
theorem split_two (r s : V) (_hne : r ≠ s) (f : (V → D) → ℂ) :
    (∑ x, f x) = (Fintype.card D : ℂ)⁻¹ ^ 2 *
      ∑ x, ∑ a, ∑ b, f (update (update x r a) s b) :=
  split_two_field r s f

/-- Extraction for the three coordinates of a triangle. -/
theorem split_three (r s t : V) (_hrs : r ≠ s) (_hrt : r ≠ t) (_hst : s ≠ t)
    (f : (V → D) → ℂ) :
    (∑ x, f x) = (Fintype.card D : ℂ)⁻¹ ^ 3 *
      ∑ x, ∑ a, ∑ b, ∑ c, f (update (update (update x r a) s b) t c) :=
  split_three_field r s t f

end Entangled.Atom
