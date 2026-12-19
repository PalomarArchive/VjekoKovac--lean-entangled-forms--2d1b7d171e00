module

public import Entangled.PlaneIBPPair
public import Entangled.MovePathMass

/-!
# Size and positivity of the pair envelope

An individual product of two nonexterior cell masses fits inside
the envelope, which is positive at all finite centres and positive
scales when the box radius is positive.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Finset Set

variable (n m : ℕ) {t : ℝ}

theorem enlargedMass_product_le_boundedPair (ht : 0 < t) (x y : ℝ)
    {a b : Fin (m+2)} (ha : a ≠ 0) (hb : b ≠ 0) :
    enlargedMass n m t x a * enlargedMass n m t y b ≤ boundedPair n m t x y := by
  have hn (i j) := mul_nonneg (enlargedMass_nonneg n m ht x i) (enlargedMass_nonneg n m ht y j)
  exact (single_le_sum (fun j _ => hn a j) (mem_erase.mpr ⟨hb, mem_univ b⟩)).trans
    (single_le_sum (fun i _ => sum_nonneg fun j _ => hn i j) (mem_erase.mpr ⟨ha, mem_univ a⟩))

theorem boundedPair_pos (hn : 0 < n) (ht : 0 < t) (x y : ℝ) :
    0 < boundedPair n m t x y := by
  let j := Fin.succ (0 : Fin (m+1))
  have hj : j ≠ 0 := Fin.succ_ne_zero _
  have hp (z : ℝ) : 0 < enlargedMass n m t z j := by
    have hu : ∀ i : Unit, (fun _ => (1:ℝ)) i ∈ Icc (1:ℝ) 2 := fun _ => ⟨le_rfl, by norm_num⟩
    exact pos_of_mul_pos_right
      ((varianceMass_pos n m hn hu ht (fun _ => z) () j).trans_le
        (varianceMass_le_enlarged n m hu ht (fun _ => z) () j)) (by norm_num)
  exact (mul_pos (hp x) (hp y)).trans_le
    (enlargedMass_product_le_boundedPair n m ht x y hj hj)

theorem boundedPair_le_one (ht : 0 < t) (x y : ℝ) :
    boundedPair n m t x y ≤ 1 := by
  have hu (z : ℝ) :
      ∑ i ∈ (Finset.univ.erase (0 : Fin (m+2))), enlargedMass n m t z i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ =>
      enlargedMass_nonneg n m ht z i).trans_eq (enlargedMass_sum n m ht z)
  simp only [boundedPair, ← Finset.mul_sum, ← Finset.sum_mul]
  exact (mul_le_of_le_one_right (sum_nonneg fun i _ => enlargedMass_nonneg n m ht x i)
    (hu y)).trans (hu x)

end Entangled.ContinuousGrid
