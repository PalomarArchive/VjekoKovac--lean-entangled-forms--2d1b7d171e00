module

public import Entangled.AtomTriangleMatrix
public import Entangled.AtomPair

/-!
# A triangle product evaluated on one row

At fixed outside variables open the product of two edge matrices
and the intervening diagonal multiplier. The two neighbours are
retained as the free matrix indices. Squaring restores both of their
cell masses and leaves the full, unnormalized star at the middle row.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle.High
open Matrix Finset Function

variable {V E D : Type} [Fintype E] [DecidableEq V]
    (G : Graph V E) (μ σ : V → D → ℝ) (F : E → D × D → ℝ) {r s t : V}

theorem side_flip (hrs : r ≠ s) (a b : D) (e : E) :
    side G F r s a b e = side G F s r b a e := by
  by_cases hr : touch G r e
  · by_cases hs : touch G s e
    · rcases ends G hrs e hr hs with ⟨hl,hu⟩|⟨hl,hu⟩ <;>
        simp only [side, ite_eq_left (And.intro hr hs), ite_eq_left (And.intro hs hr), hl,
          ite_true, ite_eq_right hrs, ite_eq_right hrs.symm]
    · simp [side, hs]
  simp [side, hr]

theorem mat_flip (hrs : r ≠ s) :
    (mat G μ F r s)ᵀ = mat G μ F s r := by
  ext x y
  simp only [mat, matrixOf, transpose_apply, Matrix.of_apply, link, side_flip G F hrs y x]
  ring

theorem row_edges (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (x : V → D) (a b c : D) :
    (∏ e, if touch G r e then edgeVal G F (update (update (update x s b) t c) r a) e
      else 1) =
      (∏ e, incident G F r s t x a e) * link G F s r b a * link G F r t a c := by
  unfold link
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  let y := update (update (update x s b) t c) r a
  have yr : y r = a := by simp [y]
  have ys : y s = b := by simp [y,hrs.symm,hst]
  have yt : y t = c := by simp [y,hrt.symm]
  by_cases hr : touch G r e
  · by_cases hs : touch G s e
    · have ht : ¬ touch G t e := by
        rcases ends G hrs e hr hs with ⟨hl,hu⟩|⟨hl,hu⟩ <;> simp [touch,hl,hu,hrt,hst]
      have h := side_val G F hrs.symm y e hs hr
      rw [ys,yr] at h
      rw [h]
      simp [incident, hr, hs, ht, side, y]
    by_cases ht : touch G t e
    · have h := side_val G F hrt y e hr ht
      rw [yr,yt] at h
      rw [h]
      simp [incident, hr, hs, ht, side, y]
    rw [update_comm hrt.symm, val_away G F _ t _ e ht, update_comm hrs.symm,
      val_away G F _ s _ e hs]
    simp [incident, side, hr,hs,ht]
  simp [incident, side, hr]

variable [Fintype D]

/-- Full incident row in the same orientation as `Atom.star`. -/
def row (r : V) (x : V → D) :=
  Atom.star G μ (fun i z => (σ i z : ℂ)) (fun e z => (F e z : ℂ)) r x

theorem row_expand (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (x : V → D) (b c : D) :
    row G μ σ F r (update (update x s b) t c) =
      ((∑ a, μ r a * multiplier G σ F r s t x a * link G F s r b a *
        link G F r t a c : ℝ) : ℂ) := by
  rw [row, Atom.star, Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  have h := row_edges G F hrs hrt hst x a b c
  unfold multiplier
  have he := congrArg (fun z : ℝ => (μ r a * σ r a) * z) h
  have hu := congrArg (fun z : ℝ => (z : ℂ)) he
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, apply_ite Complex.ofReal, Complex.ofReal_one] at hu
  simpa only [Atom.line, Atom.meets, Atom.val, touch, edgeVal, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc] using hu

variable [DecidableEq D]

theorem row_product (hμ : ∀ i x, 0 ≤ μ i x)
    (r s t : V) (x : V → D) (b c : D) :
    (mat G μ F s r * diagV G σ F r s t x * mat G μ F r t) b c =
      (Real.sqrt (μ s b) * Real.sqrt (μ t c)) *
        ∑ a, μ r a * multiplier G σ F r s t x a * link G F s r b a * link G F r t a c := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [diagV, Matrix.mul_diagonal, mat, mat, matrixOf, matrixOf, Matrix.of_apply, Matrix.of_apply]
  linear_combination Real.sqrt (μ s b) * Real.sqrt (μ t c) * multiplier G σ F r s t x a *
    link G F s r b a * link G F r t a c * Real.sq_sqrt (hμ r a)

theorem row_square (hμ : ∀ i x, 0 ≤ μ i x) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (x : V → D) (b c : D) :
    ((mat G μ F s r * diagV G σ F r s t x * mat G μ F r t) b c)^2 =
      μ s b * μ t c * ‖row G μ σ F r (update (update x s b) t c)‖^2 := by
  rw [row_product G μ σ F hμ, row_expand G μ σ F hrs hrt hst, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hμ s b), Real.sq_sqrt (hμ t c)]

end Entangled.Atom.Triangle.High
