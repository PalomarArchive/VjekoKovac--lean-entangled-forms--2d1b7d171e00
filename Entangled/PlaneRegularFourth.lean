module

public import Entangled.EnlargedCells

/-!
# Fourth moments on a Gaussian cell

A square-root mass differentiated twice can produce two factors of
the cell score at the same vertex. The fourth moment provides a bound
even when the reference mass approaches zero. The pointwise comparison
extends the polynomial estimate of EnlargedDensity to degree four.
-/

@[expose] public noncomputable section
namespace Entangled.Heat
open Real MeasureTheory

private theorem polynomial_fourth (u : ℝ) :
    (1+u^2)^2 * exp (-(u^2/4)) ≤ 8^10 * ((1+|u|)^6)⁻¹ := by
  have he : 1+|u| ≤ 8 * exp (u^2/40) := by
    nlinarith [Real.add_one_le_exp (u^2/40), sq_nonneg (|u|-3), sq_abs u, abs_nonneg u]
  have hp : (1+|u|)^10 ≤ 8^10 * exp (u^2/4) := by
    refine (pow_le_pow_left₀ (by positivity) he 10).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring_nf
  rw [Real.exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hu : 1+u^2 ≤ (1+|u|)^2 := by nlinarith [sq_abs u, abs_nonneg u]
  refine le_trans ?_ hp
  convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2)
    (show 0 ≤ (1+|u|)^6 by positivity) using 1
  ring

theorem gaussian_fourth_le_enlarged {α t : ℝ} (ha : 1 ≤ α) (ha' : α ≤ 2)
    (ht : 0 < t) (x : ℝ) :
    (1 + (x/(α*t))^2)^2 * g (α*t^2) x ≤ 8^10 * enlarged t x := by
  have ha0 : 0 < α := by linarith
  have hd : t ≤ √(2 * π * (α*t^2)) := by
    exact (Real.sqrt_sq ht.le).symm.le.trans (sqrt_le_sqrt (by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [Real.two_le_pi])))
  have he : exp (-(x^2) / (2 * (α*t^2))) ≤ exp (-((x/t)^2/4)) := by
    rw [exp_le_exp, neg_div, neg_le_neg_iff, div_pow, div_div]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_right ha' (sq_nonneg t)]
  have hs : (x/(α*t))^2 ≤ (x/t)^2 := by
    rw [div_pow, div_pow]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    exact pow_le_pow_left₀ ht.le (le_mul_of_one_le_left ht.le ha) _
  have hg : g (α*t^2) x ≤ exp (-((x/t)^2/4)) / t :=
    (div_le_div_of_nonneg_left (exp_pos _).le ht hd).trans
      (div_le_div_of_nonneg_right he ht.le)
  calc
    _ ≤ (1+(x/t)^2)^2 * (exp (-((x/t)^2/4)) / t) :=
      mul_le_mul (by gcongr) hg (g_pos (by positivity) x).le (by positivity)
    _ ≤ 8^10 * ((1+|x/t|)^6)⁻¹ / t := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (polynomial_fourth _) ht.le
    _ ≤ 8^10 * enlarged t x := by
      rw [abs_div, abs_of_pos ht, enlarged, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_eq_mul_inv, mul_comm, div_eq_mul_inv (5/2 : ℝ)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (by norm_num)) (by positivity)

end Entangled.Heat

namespace Entangled.ContinuousGrid
open MeasureTheory Set Real

variable {μ : Measure ℝ} {α t : ℝ}

private theorem tangent_integral {g f B : ℝ → ℝ} (hg : Integrable g μ)
    (hf : Integrable (fun x => f x * g x) μ) (hb : Integrable B μ)
    (hp : ∀ x, 0 ≤ g x) (hpos : 0 < ∫ x, g x ∂μ) {k : ℕ}
    (h : ∀ x, (f x)^k * g x ≤ B x)
    (htan : ∀ u v : ℝ, k * u^(k-1)*v - (k-1:ℝ)*u^k ≤ v^k) :
    ((∫ x, f x * g x ∂μ) / ∫ x, g x ∂μ)^k * (∫ x, g x ∂μ) ≤ ∫ x, B x ∂μ := by
  let c := (∫ x, f x * g x ∂μ) / ∫ x, g x ∂μ
  have he : (∫ x, f x * g x ∂μ) = c * (∫ x, g x ∂μ) :=
    (div_mul_cancel₀ _ hpos.ne').symm
  have hl := integral_mono ((hf.const_mul (k * c^(k-1))).sub
    (hg.const_mul ((k-1:ℝ)*c^k))) hb (fun x => by
      change _ * (f x * g x) - _ * g x ≤ B x
      rw [← mul_assoc, ← sub_mul]
      exact (mul_le_mul_of_nonneg_right (htan c _) (hp x)).trans (h x))
  simp only [Pi.sub_apply] at hl
  rw [integral_sub (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul,
    he] at hl
  have hk : 1 ≤ k ∨ k = 0 := by omega
  change c^k * _ ≤ _
  refine le_trans (le_of_eq ?_) hl
  rcases hk with h|rfl
  · rw [← mul_assoc _ c, mul_assoc (k:ℝ), ← pow_succ, Nat.sub_add_cancel h]
    ring
  · norm_num

theorem gaussianCell_higher_moments (hμ : μ ≤ volume) (ha : 1 ≤ α) (ha' : α ≤ 2)
    (ht : 0 < t) (p : ℝ) :
    let M := gaussianCell μ (α*t^2) p
    (t * gaussianCellFirst μ (α*t^2) p / M)^4 * M ≤ 8^10 * enlargedCell μ t p ∧
    (t^2 * gaussianCellSecond μ (α*t^2) p / M)^2 * M ≤ 8^10 * enlargedCell μ t p := by
  intro M
  by_cases hm : μ = 0
  · simp [M, hm, gaussianCell, enlargedCell]
  have hα := zero_lt_one.trans_le ha
  have hs : 0 < α*t^2 := by positivity
  let g (x : ℝ) := Heat.g (α*t^2) (x-p)
  let z (x : ℝ) := (x-p)/(α*t)
  let B (x : ℝ) := 8^10 * Heat.enlarged t (x-p)
  have hg := ((Heat.g_integrable hs).comp_sub_right p).mono_measure hμ
  have hb : Integrable B μ :=
    (((Heat.enlarged_integrable ht).comp_sub_right p).mono_measure hμ).const_mul _
  have hp : ∀ x, 0 ≤ g x := fun x => (Heat.g_pos hs _).le
  have hpos : 0 < ∫ x, g x ∂μ := gaussianCell_positive hμ hm hs p
  have h₁ (x : ℝ) : t * ((x-p)/(α*t^2) * Heat.g (α*t^2) (x-p)) = z x * g x := by
    unfold z g; field_simp
  have h₂ (x : ℝ) : t^2 * (((x-p)^2-α*t^2)/(α*t^2)^2 * Heat.g (α*t^2) (x-p)) =
      (z x^2 - α⁻¹) * g x := by
    unfold z g; field_simp
  have b : 8^10 * enlargedCell μ t p = ∫ x, B x ∂μ := (integral_const_mul _ _).symm
  rw [b, gaussianCellFirst, gaussianCellSecond, ← integral_const_mul, ← integral_const_mul]
  simp_rw [h₁, h₂]
  constructor
  · have hf := (gaussianCell_first hμ hs p).1.const_mul t
    simp_rw [h₁] at hf
    refine tangent_integral (g := g) (f := z) (k := 4) hg hf hb hp hpos ?_ ?_
    · intro x
      refine le_trans ?_ (Heat.gaussian_fourth_le_enlarged ha ha' ht (x-p))
      exact mul_le_mul_of_nonneg_right (show z x^4 ≤ (1 + z x^2)^2 by
        nlinarith [sq_nonneg (z x)]) (hp x)
    · intro u v
      norm_num
      nlinarith only [mul_nonneg (sq_nonneg (u-v))
        (add_nonneg (sq_nonneg (v+u)) (mul_nonneg zero_le_two (sq_nonneg u)))]
  · have hf := (gaussianCell_second hμ hs p).1.const_mul (t^2)
    simp_rw [h₂] at hf
    refine tangent_integral (g := g) (f := fun x => z x^2 - α⁻¹) (k := 2)
      hg hf hb hp hpos ?_ ?_
    · intro x
      refine le_trans ?_ (Heat.gaussian_fourth_le_enlarged ha ha' ht (x-p))
      have he : |z x^2 - α⁻¹| ≤ 1 + z x^2 :=
        abs_le.mpr ⟨by linarith [inv_le_one_of_one_le₀ ha, sq_nonneg (z x)],
          by linarith [(inv_pos.mpr hα)]⟩
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
        (he.trans (le_abs_self _))) (hp x)
    · intro u v
      norm_num
      nlinarith only [sq_nonneg (u-v)]

end Entangled.ContinuousGrid
