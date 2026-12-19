module

public import Entangled.PlaneRareStar
public import Entangled.PlaneColumnScale
public import Entangled.PlaneColumnRare

/-!
# Resolvent comparison for ordinary and exceptional columns

This applies the coefficient inequality of MixedRareHessian to actual
first-derivative directions in the space of masses. Each ordinary
column is allowed a total mass up to C². The rescaling from
PlaneColumnScale leaves the product block and all insertions unchanged.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

theorem kernelBound.enlarge {I : Type} [Fintype I] {r : I → ℝ} {P : Matrix I I ℝ}
    {δ m C : ℝ} (h : kernelBound r P δ m) (hr : ∀ i, 0 < r i) (hm : 0 ≤ m)
    (hc : 1 ≤ C) : kernelBound (fun i => C * r i) P δ m := by
  have hc' := zero_le_one.trans hc
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, fun i j => ?_⟩
  · have hh := mul_le_mul_of_nonneg_left (h.integrals.row i) hc'
    rw [mul_left_comm C m] at hh
    simp only [mul_left_comm |(_ : ℝ)| C, ← Finset.mul_sum]
    exact hh
  · have hh := mul_le_mul_of_nonneg_left (h.integrals.col j) hc'
    rw [mul_left_comm C m] at hh
    simp only [mul_left_comm |(_ : ℝ)| C, ← Finset.mul_sum]
    exact hh
  · exact (h.point i j).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (le_mul_of_one_le_left (hr _).le hc)
        (le_mul_of_one_le_left (hr _).le hc) (hr _).le (mul_nonneg hc' (hr _).le)) hm)

end Entangled.Spectral

namespace Entangled.ContinuousGrid.RareStar
open Matrix Finset Spectral Column

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (A : RareStar V D) {R : Reference V D} {t : ℝ} {p : V → ℝ}
    {δ k l b m M c : ℝ}

theorem pairs (ht : 0 < t) (hmass : ∀ i x, 0 < R.mass t p i x)
    (hs : small l (A.S (R.mass t p))) :
    let X := R.mass t p
    let d := R.Z t p
    let U := corr (A.S X) (d A.a)
    let T := res l (A.S X) * U * res l (A.S X)
    pairCost A.a A.s (R.Q (A.E l) t p) =
      (∑ i ∈ A.s, |hsDot (word (A.radius X) (A.edges X) A.s (chooseDir d {i})) T|) +
      ∑ ij ∈ A.s.offDiag,
        |hsDot (word (A.radius X) (A.edges X) A.s (chooseDir d {ij.1,ij.2}))
          (resProduct l (A.S X))| := by
  intro X d U T
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun ij hij => ?_)
  · exact congrArg abs (A.Q_special_pair ht hmass hs hi)
  · obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hij
    exact congrArg abs (A.Q_ordinary_pair ht hmass hs hi hj hne)

/-- The coefficient of the ordinary edge energies after harmless
enlargement to compensate for the total mass bound. -/
def ordinaryCost (A : RareStar V D) (c m M l : ℝ) :=
  (8 * M^2 * (A.s.card + 1) / l + 48 * M * m * A.s.offDiag.card) *
    (c^(A.s.card-1))^4

theorem comparison (ht : 0 < t) (hmass : ∀ i x, 0 < R.mass t p i x)
    (hd : 0 < δ) (hm : 0 ≤ m) (hM : 1 ≤ M) (hc : 1 ≤ c)
    (hk : 0 < k) (hl : 0 < l) (hl' : l ≤ 1) (hb : l*b ≤ 1/4)
    (hop : opSq (A.S (R.mass t p))ᵀ b)
    (hp : kernelBound (A.radius (R.mass t p)) (resProduct l (A.S (R.mass t p))) δ m)
    (hf : ∀ i ∈ A.s, ∀ x, rowSq (A.edges (R.mass t p) i) x ≤
      (c * A.radius (R.mass t p) x)^2) :
    let X := R.mass t p
    let d := R.Z t p
    let Q := R.Q (A.E l) t p
    (-(A.ordinaryCost c m M l * edgeCost δ (A.edges X) A.s d +
      16 * A.s.card * (exceptionalConst δ k (A.S X) * exceptionalCost δ k (A.S X) (d A.a))) ≤
      Q A.a A.a - M * pairCost A.a A.s Q) := by
  intro X d Q
  have hs := small_of_op hop hl.le hb
  have hr (x : D) : 0 < A.radius X x := Real.sqrt_pos.mpr (hmass _ _)
  have hc' : 1 ≤ c ^ A.s.card := one_le_pow₀ hc
  have hr' (x : D) : 0 < c ^ A.s.card * A.radius X x :=
    mul_pos (zero_lt_one.trans_le hc') (hr x)
  have he := (rare_hessian hr' hd hm hM hk hl hl' hb hop (hp.enlarge hr hm hc')
    (row_enlarge hf) d (d A.a) (pairs := A.s.offDiag) (fun _ h => mem_offDiag.mp h)).2
  simp only [block_enlarge hc, word_enlarge hc] at he
  unfold Q
  rw [A.Q_special ht hmass hs, A.pairs ht hmass hs]
  refine le_trans ?_ he
  apply neg_le_neg
  refine add_le_add_left ?_ _
  rw [ordinaryCost, mul_assoc _ ((c^(A.s.card-1))^4) (edgeCost _ _ _ _)]
  have hM' := zero_le_one.trans hM
  exact mul_le_mul_of_nonneg_left (edgeCost_enlarge hd hc (A.edges X) A.s d) (by positivity)

end Entangled.ContinuousGrid.RareStar
