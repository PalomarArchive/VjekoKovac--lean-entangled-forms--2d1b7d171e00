module

public import Entangled.PlaneColumnJet
public import Entangled.PlaneIBPPairBounds
public import Entangled.AtomWeights

/-!
# Decay of a single normalized edge and its two measure derivatives

The kernel bound may depend on the weights frozen at the base point.
Vanishing on the exterior labels allows the same pair of bounded
Gaussian coordinates to be retained in every derivative.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Real Matrix
open scoped Matrix.Norms.Elementwise

variable {V : Type}

theorem edge_jet {K : ℝ} (n m : ℕ) {t : ℝ} (p : V → ℝ) (ht : 0 < t) (r a : V)
    (X Y Z : V → Fin (m+2) → ℝ) (F : Fin (m+2) → Fin (m+2) → ℝ)
    (hK : 0 ≤ K) (hF : ∀ i j, |F i j| ≤ K) (hL : ∀ y, F 0 y = 0)
    (hR : ∀ x, F x 0 = 0) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i x, Column.Jet (fun s u => √((X + s • Y + u • Z) i x))
      (B * √(enlargedMass n m t (p i) x))) :
    Column.Jet (fun s u => Atom.matrixOf ((X + s • Y + u • Z) r) ((X + s • Y + u • Z) a) F)
      ((16 * K * B^2) * √(boundedPair n m t (p r) (p a))) := by
  refine Column.Jet.matrix (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hB _)) (sqrt_nonneg _)) (fun i j => ?_)
  simp only [Atom.matrixOf, Matrix.of_apply]
  refine (((h r i).mul (Column.Jet.const (F i j))).mul (h a j)).mono ?_
  by_cases hi : i = 0
  · rw [hi, hL, abs_zero, mul_zero, mul_zero, zero_mul]
    positivity
  by_cases hj : j = 0
  · rw [hj, hR, abs_zero, mul_zero, mul_zero, zero_mul]
    positivity
  have he := sqrt_le_sqrt (enlargedMass_product_le_boundedPair n m ht (p r) (p a) hi hj)
  rw [sqrt_mul (enlargedMass_nonneg n m ht _ _)] at he
  refine le_trans (b := 16 * |F i j| * B^2 * (√(enlargedMass n m t (p r) i) *
    √(enlargedMass n m t (p a) j))) (le_of_eq (by ring)) ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF i j) (by norm_num)) (sq_nonneg _))
    he (by positivity) (by positivity)

end Entangled.ContinuousGrid
