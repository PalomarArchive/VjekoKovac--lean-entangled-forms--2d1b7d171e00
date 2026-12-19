module

public import Entangled.PlaneColumnIntegral
public import Entangled.MixedPolar
public import Entangled.MoveLog

/-!
# Single-edge charges for products of bounded kernels

Each ordered mixed pair is controlled by one geometric mean of the
two individual edge costs. The sum uses only the number of columns.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Column
open MeasureTheory Finset Spectral Matrix

variable {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} {r : V} {w Q : Ω → V → V → ℝ} {M A C W : ℝ}

theorem log_columns (r : V) (w Q : V → V → ℝ) (B : V → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hq : ∀ i, 0 ≤ Q i i)
    (hw : ∀ i j, |w i j| ≤ W) (hW : 0 ≤ W) (hc : 0 ≤ C)
    (hm : ∀ i j, i ≠ r → j ≠ r → i ≠ j →
      |Q i j| ≤ C * Real.sqrt (B i * B j)) :
    -((W * C * (univ.erase r).card) * (∑ i ∈ univ.erase r, B i)) ≤
      (∑ i ∈ univ.erase r, Q i i)/2 + cross r w Q := by
  let s := univ.erase r
  have hn := sum_nonneg (s := s) (fun i _ => hq i)
  apply le_add_of_nonneg_of_le (div_nonneg hn zero_le_two)
  have he (i j : V) (hi : i ∈ s) (hj : j ∈ s.erase i) :
      -(w i j * Q i j) ≤ (W * C / 2) * (B i + B j) := by
    obtain ⟨hji, hj⟩ := mem_erase.mp hj
    have hu := hm i j (mem_erase.mp hi).1 (mem_erase.mp hj).1 hji.symm
    have hh : Real.sqrt (B i * B j) ≤ (B i + B j)/2 := by
      rw [Real.sqrt_mul (hB i)]
      nlinarith only [Real.sq_sqrt (hB i), Real.sq_sqrt (hB j),
        sq_nonneg (Real.sqrt (B i) - Real.sqrt (B j))]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (hw i j) (hu.trans (mul_le_mul_of_nonneg_left hh hc))
      (abs_nonneg _) hW).trans_eq (by ring)
  apply neg_le.mp
  unfold cross
  rw [← sum_neg_distrib]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, W * C / 2 * (B i + B j) := by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_neg_distrib]
      exact (sum_le_sum (he i · hi ·)).trans (sum_le_sum_of_subset_of_nonneg
        (erase_subset i s) (fun j _ _ => mul_nonneg (by positivity) (add_nonneg (hB i) (hB j))))
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, s]
      ring

/-- Apply the integrated single-edge bounds with the same variance and
measure as the signed star estimate. Inactive columns can have Bᵢ = 0. -/
theorem Budget.log_row (h : Budget μ r w Q M) (B : V → Ω → ℝ)
    (hB : ∀ i, Diagonal μ (B i) A) (hf : AEStronglyMeasurable (fun x => Q x r r) μ)
    (hq : ∀ᵐ x ∂μ, ∀ i, 0 ≤ Q x i i)
    (hw : ∀ᵐ x ∂μ, ∀ i j, |w x i j| ≤ W) (hW : 0 ≤ W) (hc : 0 ≤ C)
    (hm : ∀ᵐ x ∂μ, ∀ i j, i ≠ r → j ≠ r → i ≠ j →
      |Q x i j| ≤ C * Real.sqrt (B i x * B j x)) :
    Diagonal μ (fun x => Q x r r)
      (2 * (M + W * C * (univ.erase r).card * ((univ.erase r).card * A))) := by
  refine h.absorb (by positivity) (Diagonal.total (s := univ.erase r) (fun i _ => hB i))
    hf (hq.mono fun _ hx => hx r) ?_
  have hb : ∀ᵐ x ∂μ, ∀ i, 0 ≤ B i x := ae_all_iff.mpr fun i => (hB i).nonneg
  filter_upwards [hb,hq,hw,hm] with x hx hq' hw' hm'
  exact log_columns r _ _ _ hx hq' hw' hW hc hm'

section Matrix
variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L]
    {δ b : ℝ} {a : I → ℝ} {F : V → Matrix I J ℝ} {S : Matrix I L ℝ}
    {s u : Finset V} {i j : V}

omit [Fintype V] in
/-- One coefficient for either location of the two column indices.
The bound is uniform as soon as the energy of the whole operator is. -/
theorem log_coefficient (hd : 0 < δ) (hd' : δ ≤ 1/2) (ha : ∀ x, 0 < a x)
    (hF : ∀ k x, rowSq (F k) x ≤ a x ^ 2)
    (hS : ∀ x, rowSq S x ≤ (2 * a x) ^ 2) (hb : energy S ≤ b ^ 2)
    (hs : dominated (block a F s) S) (hu : dominated (block a F u) S)
    (hi : i ∈ s) (hj : j ∈ u) (hij : i ≠ j) (d : V → J → ℝ) :
    let q := if s = u then mixedCoefficient δ S a F s d i j
      else polarization δ S (word a F s (chooseDir d {i})) (word a F u (chooseDir d {j}))
    |q| ≤ 152 * ((3 + 2*b^2) * Real.log (2/δ)) *
      Real.sqrt (gramHessian δ (F i) (corr (F i) (d i)) *
        gramHessian δ (F j) (corr (F j) (d j))) := by
  have hl := logSize_budget hd hd' S hb
  dsimp only
  split
  · rename_i h
    subst u
    exact (mixed_coefficient ha (fun k _ => hF k) hS hs hd hi hj hij d).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hl]) (Real.sqrt_nonneg _))
  exact (different_blocks ha hF hs hu hd hi hj d).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hl, one_le_logSize hd S]) (Real.sqrt_nonneg _))

end Matrix
end Entangled.ContinuousGrid.Column
