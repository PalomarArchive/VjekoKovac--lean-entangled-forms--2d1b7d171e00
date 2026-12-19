module

public import Entangled.PlaneColumnWord

/-!
# Gram words on arbitrary injectively indexed stars

Passing from a column index type to its image commutes with the
multiaffine Gram formula. No change of orthonormal basis is needed.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Reference
open Spectral Matrix Finset

variable {V D I : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] (R : Reference V D) (t : ℝ) (p : V → ℝ)
    (μ : D → ℝ) (ν : V → D → ℝ) (K : V → D → D → ℝ)
    (hμ : ∀ i, 0 < μ i) {v : I → V} (hv : Function.Injective v)

omit [Fintype V] in
include hμ hv in
theorem corr_image (d : V → D → ℝ) :
    corr (massBlock μ (fun i => ν (v i)) (fun i => K (v i)))
      (fun y => ∏ i, d (v i) (y i)) =
    word (fun x => Real.sqrt (μ x)) (fun i => Atom.matrixOf μ (ν i) (K i)) (univ.image v) d := by
  ext x y
  rw [corr_entry, word, Matrix.of_apply, prod_image hv.injOn]
  simp only [corr_entry, sum_div]
  rw [Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have h (i : I) : Atom.matrixOf μ (ν (v i)) (K (v i)) x (z i) * d (v i) (z i) *
      Atom.matrixOf μ (ν (v i)) (K (v i)) y (z i) / (Real.sqrt (μ x) * Real.sqrt (μ y)) =
      (K (v i) x (z i) * Real.sqrt (ν (v i) (z i))) * d (v i) (z i) *
      (K (v i) y (z i) * Real.sqrt (ν (v i) (z i))) := by
    have hx := Real.sqrt_pos.mpr (hμ x)
    have hy := Real.sqrt_pos.mpr (hμ y)
    simp only [Atom.matrixOf, Matrix.of_apply]
    field_simp
  simp only [massBlock, Matrix.of_apply, h, prod_mul_distrib]
  ring

omit [Fintype V] [Fintype D] [DecidableEq D] [DecidableEq I] in
theorem columnZ_absent {v : I → V} {i : V} (h : ∀ k, v k ≠ i) :
    R.columnZ t p v i = 0 := by
  ext y
  simp [columnZ,h]

omit [Fintype V] [Fintype D] [DecidableEq D] [DecidableEq I] in
include hv in
theorem columnZ_image (i : V) (hi : i ∈ univ.image v) :
    R.columnZ t p v i = fun y => ∏ k, chooseDir (R.Z t p) {i} (v k) (y k) := by
  classical
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  funext y
  rw [columnZ, sum_eq_single k (fun j _ h => by simp [hv.ne h]) (by simp),
    prod_eq_single k (fun j _ h => by simp [chooseDir, hv.ne h]) (by simp)]
  simp [chooseDir]

omit [Fintype V] [Fintype D] [DecidableEq D] [DecidableEq I] in
include hv in
theorem columnZ_image_pair (i j : V) (hi : i ∈ univ.image v)
    (hj : j ∈ univ.image v) (hne : i ≠ j) :
    R.columnZ t p v i * R.columnZ t p v j =
      fun y => ∏ k, chooseDir (R.Z t p) {i,j} (v k) (y k) := by
  rw [R.columnZ_image t p hv i hi, R.columnZ_image t p hv j hj]
  funext y
  rw [Pi.mul_apply, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  by_cases hk : v k = i
  · simp [chooseDir, hk, hne]
  · simp [chooseDir, hk]

omit [Fintype V] in
include hμ hv in
theorem star_words :
    Column.Words (fun x => Real.sqrt (μ x)) (fun i => Atom.matrixOf μ (ν i) (K i)) (R.Z t p)
      (massBlock μ (fun i => ν (v i)) (fun i => K (v i))) (R.columnZ t p v) := by
  let S := massBlock μ (fun i => ν (v i)) (fun i => K (v i))
  have hs : dominated (block (fun x => Real.sqrt (μ x))
      (fun i => Atom.matrixOf μ (ν i) (K i)) (univ.image v)) S := by
    refine dominated_congr ?_ (dominated_self S)
    rw [block_gram, ← corr_image μ ν K hμ hv]
    simp only [Pi.one_apply, prod_const_one]
    exact corr_one _
  have hn (i : V) (h : i ∉ univ.image v) : R.columnZ t p v i = 0 :=
    R.columnZ_absent t p (fun k he => h (mem_image.mpr ⟨k,mem_univ _,he⟩))
  constructor
  · intro i
    by_cases hi : i ∈ univ.image v
    · refine Or.inr ⟨_,hi,hs,?_⟩
      rw [R.columnZ_image t p hv i hi, corr_image μ ν K hμ hv]
    exact Or.inl (by rw [hn i hi, corr_zero])
  · intro i j hne
    by_cases hi : i ∈ univ.image v
    · by_cases hj : j ∈ univ.image v
      · refine Or.inr ⟨_,hi,hj,hs,?_⟩
        rw [R.columnZ_image_pair t p hv i j hi hj hne, corr_image μ ν K hμ hv]
      exact Or.inl (by rw [hn j hj, mul_zero, corr_zero])
    exact Or.inl (by rw [hn i hi, zero_mul, corr_zero])

end Entangled.ContinuousGrid.Reference
