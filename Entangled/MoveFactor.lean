module

public import Entangled.MoveWeights

/-!
# Absorbing the changing densities into a bounded star

On an ordinary vertex the changing factor is √(w/M). At an endpoint
of the factor S/K it simplifies to τ/(2√w), because K = 4/τ².
Each factor is multiplied by the fixed square root of the reference
cell mass. This representation also differentiates at massless cells.
-/

@[expose] public noncomputable section
namespace Entangled.Motion
open Finset Real

variable {V D : Type} [Fintype D] {ν : V → D → ℝ} {τ L : ℝ}

/-- The fixed reference masses and an insertion direction. Both a
Gaussian direction and the constant directions zero and one are allowed. -/
structure Slice (ν : V → D → ℝ) (i : V) (L : ℝ) where
  μ : D → ℝ
  z : D → ℝ
  nonneg : ∀ x, 0 ≤ μ x
  pos : 0 ≤ L
  base : ∀ x, μ x ≤ L * ν i x
  moment : ∀ x, μ x * z x ^ 2 ≤ L * ν i x

namespace Weights
variable (W : Weights V D ν τ) {i : V} (S : Slice ν i L)

def radius (x : D) := √(S.μ x) * √(W.γ 0 i x)

theorem radius_sq (x : D) : W.radius S x ^ 2 = S.μ x * W.γ 0 i x := by
  rw [radius, mul_pow, sq_sqrt (S.nonneg x), sq_sqrt (W.γpos i x).le]

def axis : Axis D (2*L) W.e where
  r := W.radius S
  u := W.speed i
  z := S.z
  ρ x := L * (ν i x * W.γ 0 i x)
  hr _ := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  hu := W.speed_nonneg i
  hB := mul_nonneg zero_le_two S.pos
  he := W.e_nonneg
  major x := by
    rw [W.radius_sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (S.base x) (W.γpos i x).le
  moment x := by
    rw [W.radius_sq, mul_right_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (S.moment x) (W.γpos i x).le
  size := by
    rw [← mul_sum]
    exact (mul_le_of_le_one_right S.pos (W.mass i)).trans
      (le_mul_of_one_le_left S.pos (by norm_num))
  cost := by
    rw [mul_comm 2, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (W.speed_mass i) S.pos)
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)

def factor : Factor (W.axis S) where
  val t x := √(S.μ x) * √(W.γ t i x)
  dot x := √(S.μ x) * (W.dγ i x / (2 * √(W.γ 0 i x)))
  diff x := ((W.γ_deriv i x).sqrt (W.γpos i x).ne').const_mul _
  base x := (abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).le
  speed x := by
    change |√(S.μ x) * _| ≤ W.speed i x * (√(S.μ x) * √(W.γ 0 i x))
    have hg := W.γpos i x
    have hu := W.speed_nonneg i x
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_div, abs_of_pos (by positivity : 0 < 2 * √(W.γ 0 i x)),
        mul_left_comm (W.speed i x)]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ W.γ 0 i x * W.speed i x := W.dγ_le i x
      _ ≤ 2 * (W.γ 0 i x * W.speed i x) := by nlinarith [mul_nonneg hg.le hu]
      _ = _ := by
        rw [mul_mul_mul_comm, ← sq, sq_sqrt hg.le]
        ring

theorem scaled_le (x : D) : τ/2 / √(W.w 0 i x) ≤ √(W.γ 0 i x) := by
  have hw := W.wpos i x
  have ht := W.cutoff
  have hm := W.pos
  have h : W.w 0 i x ≤ W.γ 0 i x :=
    (le_div_iff₀ hm).mpr (mul_le_of_le_one_right hw.le W.high)
  apply le_trans _ (sqrt_le_sqrt h)
  rw [div_le_iff₀ (by positivity), ← sq, sq_sqrt hw.le]
  exact W.floor i x

/-- Each endpoint of the exceptional edge contributes one such factor. -/
def scaledFactor : Factor (W.axis S) where
  val t x := √(S.μ x) * (τ/2 / √(W.w t i x))
  dot x := √(S.μ x) * ((τ/2 / √(W.w 0 i x)) * (-W.dw i x / W.w 0 i x / 2))
  diff x := by
    have hw := W.wpos i x
    have hs := Real.sqrt_pos_of_pos hw
    have hd := (hasDerivAt_const (0:ℝ) (τ/2)).div ((W.diffw i x).sqrt hw.ne') hs.ne'
    refine (hd.const_mul (√(S.μ x))).congr_deriv ?_
    rw [sq_sqrt hw.le]
    field_simp
    ring
  base x := by
    have := W.cutoff
    rw [abs_of_nonneg (by positivity : 0 ≤ √(S.μ x) * (τ/2 / √(W.w 0 i x)))]
    exact mul_le_mul_of_nonneg_left (W.scaled_le (i := i) x) (sqrt_nonneg _)
  speed x := by
    have ht := W.cutoff
    have hw := W.wpos i x
    change |√(S.μ x) * _| ≤ W.speed i x * (√(S.μ x) * √(W.γ 0 i x))
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_left_comm (W.speed i x)]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ/2 / √(W.w 0 i x)),
      abs_div, abs_div, abs_neg, abs_of_pos hw, abs_of_pos (by norm_num : (0:ℝ)<2),
      mul_comm (W.speed i x)]
    refine mul_le_mul (W.scaled_le (i := i) x) ?_ (by positivity) (sqrt_nonneg _)
    exact (half_le_self (by positivity : 0 ≤ |W.dw i x| / W.w 0 i x)).trans
      (le_add_of_nonneg_left (div_nonneg (abs_nonneg _) W.pos.le))

/-- The factor 1/K is inserted exactly once, even though both endpoints
are differentiated. This equality holds on the whole positive path. -/
theorem scaledFactor_identity {j : V} (T : Slice ν j L) (s : ℝ)
    (hm : 0 < W.M s) (x y : D) (hx : 0 < W.w s i x) (hy : 0 < W.w s j y) :
    (W.scaledFactor S).val s x * (W.scaledFactor T).val s y =
      (W.factor S).val s x * (W.factor T).val s y *
        (W.M s / (W.w s i x * W.w s j y) / (4 / τ^2)) := by
  have ht := W.cutoff
  simp only [scaledFactor, factor, γ, sqrt_div hx.le, sqrt_div hy.le]
  have hv := sqrt_pos_of_pos hm
  have hu := sqrt_pos_of_pos hx
  have hw := sqrt_pos_of_pos hy
  field_simp
  ring_nf
  simp only [sq_sqrt hm.le, sq_sqrt hx.le, sq_sqrt hy.le]
  ring

end Weights
end Entangled.Motion
