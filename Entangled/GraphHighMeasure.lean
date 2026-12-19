module

public import Entangled.GraphHighStar
public import Entangled.AtomTriangleSplit

/-!
# Outer measure of a triangle row

Only the row coordinate is initially a dummy variable. Freeing the
other two coordinates introduces normalized counting measures on them
and the actual vertex masses on the two matrix indices. A final split
at v matches the outside variables of the spectral triangle data.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle.High
open Matrix Finset Function

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    (G : Graph V E) (μ σ : V → D → ℝ) (F : E → D × D → ℝ) {r s t : V}

def outer (r : V) (w : (V → D) → ℝ) :=
  ∑ x : V → D, (∏ i, if i = r then (Fintype.card D : ℝ)⁻¹ else μ i (x i)) *
    w x * ‖row G μ σ F r x‖^2

theorem two_mass (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (x : V → D) (b c : D) :
    (Fintype.card D : ℝ)⁻¹ ^ 2 *
      (∏ i, if i = r then (Fintype.card D : ℝ)⁻¹ else μ i (update (update x s b) t c i)) =
    (∏ i, ρ μ r s t i (x i)) * μ s b * μ t c := by
  let d := (Fintype.card D : ℝ)⁻¹
  have he (j : V) (a : ℝ) : a = ∏ i : V, if i = j then a else 1 := by simp
  have hc : d^2 = (∏ i : V, if i = s then d else 1) * (∏ i : V, if i = t then d else 1) := by
    rw [← he, ← he, sq]
  rw [hc, he s (μ s b), he t (μ t c)]
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases a : i = s
  · subst i; simp [ρ,hst,hrs.symm,d]
  by_cases j : i = t
  · subst i; simp [ρ,hst.symm,hrt.symm,d]
  simp [a,j,ρ]

theorem split_mass (r s t v : V) (x : V → D) (y : D) :
    (Fintype.card D : ℝ)⁻¹ * (∏ i, ρ μ r s t i (update x v y i)) =
    leftMass μ r s t v x * ρ μ r s t v y := by
  have h (c : ℝ) : c = ∏ i, if i = v then c else 1 := by simp
  rw [h (Fintype.card D : ℝ)⁻¹, h (ρ μ r s t v y), leftMass, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases a : i = v
  · subst i; simp
  simp [a]

variable [Nonempty D] [DecidableEq D]

theorem outer_two (hμ : ∀ i x, 0 ≤ μ i x)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (w : (V → D) → ℝ) :
    outer G μ σ F r w = ∑ x : V → D, (∏ i, ρ μ r s t i (x i)) *
      ∑ b, ∑ c, w (update (update x s b) t c) *
        ((mat G μ F s r * diagV G σ F r s t x * mat G μ F r t) b c)^2 := by
  rw [outer, split_two_field s t]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [row_square G μ σ F hμ hrs hrt hst, ← mul_assoc, ← mul_assoc, two_mass μ hrs hrt hst]
  ring

theorem outer_block (hμ : ∀ i x, 0 ≤ μ i x)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (v : V) (w : (V → D) → ℝ) :
    outer G μ σ F r w = ∑ u : (V → D) × D,
      (leftMass μ r s t v u.1 * ρ μ r s t v u.2) *
      ∑ b, ∑ c, w (update (update (update u.1 v u.2) s b) t c) *
        ((mat G μ F s r * block G σ F r s t v u.1 u.2 * mat G μ F r t) b c)^2 := by
  rw [outer_two G μ σ F hμ hrs hrt hst, split_one v, Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, split_mass]
  rfl

end Entangled.Atom.Triangle.High
