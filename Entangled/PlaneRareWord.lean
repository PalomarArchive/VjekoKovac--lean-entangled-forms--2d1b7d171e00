module

public import Entangled.MoveTraceStar
public import Entangled.MixedWord
public import Entangled.AtomWeights

/-!
# Product columns and the words in the Hessian estimates

Index each ordinary arm by its own neighbouring vertex. A single
measure variation inserts that vertex's multiplier once. The product
of two distinct directions inserts exactly the pair of multipliers.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {V D : Type} [DecidableEq V]

theorem corr_block [Fintype D] [DecidableEq D] (r : D → ℝ)
    (F : V → Matrix D D ℝ) (s : Finset V) (d : V → D → ℝ) :
    corr (block r F s) (fun y => ∏ i : s, d i (y i)) = word r F s d := by
  ext i j
  rw [word, of_apply, ← grouped_cross, Matrix.mul_apply, corr_entry, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  have he : grouped r F s d i k = grouped r F s 1 i k * ∏ e : s, d e (k e) := by
    simp only [grouped, of_apply, Pi.one_apply, mul_one, ← prod_mul_distrib]
    apply prod_congr rfl
    intro e _
    rw [div_mul_eq_mul_div]
  rw [transpose_apply, he]
  simp only [block, of_apply]
  ring

omit [DecidableEq V] in
theorem massBlock_eq_block (μ : D → ℝ) (hμ : ∀ i, 0 < μ i) (ν : V → D → ℝ)
    (F : V → D → D → ℝ) (s : Finset V) :
    massBlock μ (fun i : s => ν i) (fun i : s => F i) =
      block (fun x => Real.sqrt (μ x)) (fun j => Atom.matrixOf μ (ν j) (F j)) s := by
  ext i y
  simp only [massBlock, block, grouped, Atom.matrixOf, of_apply, Pi.one_apply, mul_one,
    mul_assoc, ← prod_mul_distrib]
  refine congrArg (Real.sqrt (μ i) * ·) (prod_congr rfl fun e _ => ?_)
  rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hμ _)).ne']

end Entangled.Spectral

namespace Entangled.ContinuousGrid.Reference
open Spectral Finset

variable {V D : Type} [DecidableEq V] (R : Reference V D)
    (t : ℝ) (p : V → ℝ) (s : Finset V)

theorem columnZ_prod (i : V) (hi : i ∈ s) :
    R.columnZ t p (fun k : s => k.val) i =
      (fun y => ∏ k : s, chooseDir (R.Z t p) {i} k (y k)) := by
  funext y
  let e : s := ⟨i,hi⟩
  have he (k : s) (h : k ≠ e) : k.val ≠ i := fun hk => h (Subtype.ext hk)
  rw [columnZ, sum_eq_single e (fun k _ h => by simp [he k h]) (by simp),
    prod_eq_single e (fun k _ h => by simp [chooseDir, he k h]) (by simp)]
  simp [chooseDir, e]

theorem columnZ_pair (i j : V) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    R.columnZ t p (fun k : s => k.val) i * R.columnZ t p (fun k : s => k.val) j =
      (fun y => ∏ k : s, chooseDir (R.Z t p) {i,j} k (y k)) := by
  rw [R.columnZ_prod t p s i hi, R.columnZ_prod t p s j hj]
  funext y
  rw [Pi.mul_apply, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  by_cases hk : k.val = i
  · simp [chooseDir, hk, hne]
  · simp [chooseDir, hk]

end Entangled.ContinuousGrid.Reference

namespace Entangled.Spectral
open Matrix Filter Finset
open scoped Topology

theorem corr_weighted_near {I J : Type} [Fintype J] [DecidableEq J] (F : Matrix I J ℝ)
    (z d : J → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), corr (weightedColumns F (t • z)) d =
      corr F d + t • corr F (d * z) := by
  have hp : ∀ᶠ s in 𝓝 (0:ℝ), ∀ j, 0 ≤ 1 + (s • z) j := by
    apply eventually_all.mpr
    intro j
    have hc : ContinuousAt (fun s : ℝ => 1 + (s • z) j) 0 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact (continuousAt_const.eventually_lt hc (show 0 < 1 + ((0:ℝ) • z) j by simp)).mono
      (fun _ hs => hs.le)
  filter_upwards [hp] with t ht
  ext i j
  simp only [corr_entry, weightedColumns, mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.mul_apply]
  apply sum_congr rfl
  intro k _
  have hx := Real.sq_sqrt (ht k)
  simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
  linear_combination F i k * d k * F j k * hx

end Entangled.Spectral
