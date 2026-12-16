module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuous summation

Calculations from §§6.2–6.3 of Vjekoslav Kovač, *Entangled singular integral
forms associated with undirected graphs*. The heat equation here is for the
one-dimensional density with **variance** `α * t ^ 2`. Plane covectors and
vectors are both represented by coordinate pairs. The frequency argument is
pointwise and uses an explicit extension across all coordinate hyperplanes.
-/

noncomputable section

namespace Entangled.Heat

open Real Filter
open scoped BigOperators Topology

/-! ## Heat identities and the change of row variance -/

/-- The Gaussian density with variance `s > 0`. -/
def g (s x : ℝ) : ℝ := Real.exp (-(x ^ 2) / (2 * s)) / √(2 * π * s)

/-- The normalized odd kernel of §1.4. -/
def h (s x : ℝ) : ℝ := √s * deriv (g s) x

theorem g_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < g s x := by
  unfold g
  positivity

theorem g_spatial {s : ℝ} (_hs : 0 < s) (x : ℝ) :
    HasDerivAt (g s) (-x / s * g s x) x := by
  have hx := ((((hasDerivAt_id' x).fun_pow 2).neg.div_const (2 * s)).exp).div_const
    (√(2 * π * s))
  unfold g
  convert hx using 1
  norm_num
  ring

theorem g_center {s : ℝ} (hs : 0 < s) (x p : ℝ) :
    HasDerivAt (fun y => g s (x - y)) ((x - p) / s * g s (x - p)) p := by
  have h₁ := (g_spatial hs (x - p)).comp p ((hasDerivAt_id' p).const_sub x)
  convert h₁ using 1
  · rfl
  ring

theorem g_center_second {s : ℝ} (hs : 0 < s) (x p : ℝ) :
    deriv (deriv (fun y => g s (x - y))) p =
      ((x - p) ^ 2 - s) / s ^ 2 * g s (x - p) := by
  have hf : deriv (fun y => g s (x - y)) = fun y => (x - y) / s * g s (x - y) :=
    funext fun y => (g_center hs x y).deriv
  rw [hf]
  have h₁ := (((hasDerivAt_id' p).const_sub x).div_const s).fun_mul (g_center hs x p)
  rw [h₁.deriv]
  field_simp
  ring

theorem g_variance {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun u => g u x) ((x ^ 2 - s) / (2 * s ^ 2) * g s x) s := by
  have hr : 0 < 2 * π * s := by positivity
  have hr' : 0 < √(2 * π * s) := Real.sqrt_pos.mpr hr
  have hd : HasDerivAt (fun u => √(2 * π * u)) (√(2 * π * s) / (2 * s)) s := by
    convert ((hasDerivAt_id' s).const_mul (2 * π)).sqrt hr.ne' using 1
    field_simp
    rw [Real.sq_sqrt hr.le]
  have hn := ((hasDerivAt_const s (-(x ^ 2))).fun_div
    ((hasDerivAt_id' s).const_mul 2) (by change 2 * s ≠ 0; positivity)).exp
  unfold g
  convert hn.fun_div hd hr'.ne' using 1
  field_simp
  ring

/-- The factor on the right is `α * t ^ 2`, since differentiating in `t`
contributes a factor `2 * α * t` that cancels the heat equation's half. -/
theorem gaussian_heat {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x p : ℝ) :
    t * deriv (fun u => g (α * u ^ 2) (x - p)) t =
      α * t ^ 2 * deriv (deriv (fun y => g (α * t ^ 2) (x - y))) p := by
  have hs : 0 < α * t ^ 2 := by positivity
  have hv := (g_variance hs (x - p)).comp t (((hasDerivAt_id' t).fun_pow 2).const_mul α)
  rw [g_center_second hs]
  change t * deriv ((fun s => g s (x - p)) ∘ (fun u => α * u ^ 2)) t = _
  rw [hv.deriv]
  norm_num
  field_simp

theorem odd_center {t : ℝ} (ht : 0 < t) (x p : ℝ) :
    h (t ^ 2) (x - p) = -t * deriv (fun y => g (t ^ 2) (x - y)) p := by
  have hs : 0 < t ^ 2 := by positivity
  rw [h, Real.sqrt_sq ht.le, (g_spatial hs _).deriv, (g_center hs _ _).deriv]
  ring

/-- Factoring out the wider Gaussian gives both the Gram comparison and
a uniform bound for the multiplier used at a selected vertex. -/
theorem variance_ratio {t : ℝ} (ht : 0 < t) (x : ℝ) :
    g (t ^ 2) x = √2 * g (2 * t ^ 2) x * Real.exp (-((x / t) ^ 2 / 4)) := by
  have hr : √(2 * π * (2 * t ^ 2)) = √2 * √(2 * π * t ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have he : -(x ^ 2) / (2 * t ^ 2) =
      -(x ^ 2) / (2 * (2 * t ^ 2)) + -((x / t) ^ 2 / 4) := by
    field_simp
    ring
  unfold g
  rw [hr, he, Real.exp_add]
  field_simp

theorem gaussian_comparison {t : ℝ} (ht : 0 < t) (x : ℝ) :
    g (t ^ 2) x ≤ √2 * g (2 * t ^ 2) x := by
  rw [variance_ratio ht x]
  have h₁ : 0 < g (2 * t ^ 2) x := g_pos (by positivity) x
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem odd_multiplier_bound {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |h (t ^ 2) x / g (2 * t ^ 2) x| ≤ √2 := by
  have h₁ : 0 < g (2 * t ^ 2) x := g_pos (by positivity) x
  have hform : h (t ^ 2) x / g (2 * t ^ 2) x =
      -(x / t) * √2 / Real.exp ((x / t) ^ 2 / 4) := by
    rw [div_eq_iff h₁.ne', h, Real.sqrt_sq ht.le, (g_spatial (sq_pos_of_pos ht) x).deriv, variance_ratio ht x,
      Real.exp_neg]
    field_simp
  have hbound : |x / t| ≤ Real.exp ((x / t) ^ 2 / 4) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (|x / t| - 2), sq_abs (x / t)]
  rw [hform, abs_div, abs_of_pos (Real.exp_pos _), abs_mul, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)

/-! ## The plane vector fields of §6.2 -/

abbrev Plane := ℝ × ℝ

def eval (L v : Plane) : ℝ := L.1 * v.1 + L.2 * v.2

def det (r i : Plane) : ℝ := r.1 * i.2 - r.2 * i.1

/-- Dual vector parallel to the row covector, normalized to have pairing `A`. -/
def row (r : Plane) (A : ℝ) : Plane := (A * r.1 / eval r r, A * r.2 / eval r r)

/-- Cramer's rule with row pairing `-i(vᵣ)` and column pairing `B`. -/
def col (r i : Plane) (A B : ℝ) : Plane :=
  ((-eval i (row r A) * i.2 - B * r.2) / det r i,
   (B * r.1 + eval i (row r A) * i.1) / det r i)

theorem row_nonzero {r i : Plane} (hri : det r i ≠ 0) : eval r r ≠ 0 := by
  intro hz
  unfold eval at hz
  have h₁ : r.1 = 0 := by nlinarith [sq_nonneg r.2]
  have h₂ : r.2 = 0 := by nlinarith [sq_nonneg r.1]
  exact hri (by simp [det, h₁, h₂])

theorem row_eval {r : Plane} (hr : eval r r ≠ 0) (A : ℝ) : eval r (row r A) = A := by
  unfold row eval at *
  dsimp
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hr]
  ring

theorem col_eval {r i : Plane} (hri : det r i ≠ 0) (A B : ℝ) :
    eval i (col r i A B) = B ∧ eval i (row r A) + eval r (col r i A B) = 0 := by
  unfold col eval
  dsimp
  constructor <;> field_simp <;> unfold det <;> ring

/-- The diagonal coefficient after subtracting `β ∂_y` is exactly the
unshifted variance. The sum of both mixed row-column coefficients vanishes. -/
theorem center_motion {r i : Plane} (hri : det r i ≠ 0) (a b β : ℝ) :
    eval r (row r (a + β)) - β = a ∧
    eval i (col r i (a + β) (b + β)) - β = b ∧
    eval i (row r (a + β)) + eval r (col r i (a + β) (b + β)) = 0 := by
  obtain ⟨hc, hm⟩ := col_eval hri (a + β) (b + β)
  rw [row_eval (row_nonzero hri), hc, add_sub_cancel_right, add_sub_cancel_right]
  exact ⟨rfl, rfl, hm⟩

/-- `O(1+β)` with a constant expressed in terms of the covectors alone.
Choosing the two coordinate covectors for `L` also bounds the vector itself. -/
theorem col_bound (r i L : Plane) {a b β : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2)
    (hb : b ∈ Set.Icc (1 : ℝ) 2) (hβ : 0 ≤ β) :
    |eval L (col r i (a + β) (b + β))| ≤
      2 * (|eval L (col r i 1 0)| + |eval L (col r i 0 1)|) * (1 + β) := by
  have hl : eval L (col r i (a + β) (b + β)) =
      (a + β) * eval L (col r i 1 0) + (b + β) * eval L (col r i 0 1) := by
    simp only [col, row, eval]
    ring
  have ha' : |a + β| ≤ 2 * (1 + β) := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb' : |b + β| ≤ 2 * (1 + β) := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  rw [hl]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right ha' (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb' (abs_nonneg _))) ?_
  exact le_of_eq (by ring)

/-- Young's inequality for the error term `Rᵢ`. Here `d = ℓ e` and `q = Qᵢᵢ`. -/
theorem absorb_error {C β m d q : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) (hm : 0 ≤ m)
    (hd : 0 ≤ d) (hq : 0 ≤ q) :
    C * (1 + β) * m * (d + √(d * q)) ≤
      m * q / 2 + (C + C ^ 2 / 2) * (1 + β) ^ 2 * m * d := by
  have hineq : 2 * C * (1 + β) * √(d * q) ≤ q + (C * (1 + β)) ^ 2 * d := by
    rw [Real.sqrt_mul hd]
    nlinarith only [sq_nonneg (√q - C * (1 + β) * √d),
      Real.sq_sqrt hq, congrArg (fun x : ℝ => (C * (1 + β)) ^ 2 * x) (Real.sq_sqrt hd)]
  have ha := mul_le_mul_of_nonneg_left hineq hm
  have hb : 0 ≤ C * β * (1 + β) * m * d := by positivity
  linarith only [ha, hb]

/-- Cancellation before integration in the center plane, for a whole
star. `Q i` is the symmetric mixed derivative on the pair `(r,i)`. -/
theorem mixed_row_zero {ι : Type*} (I : Finset ι) (r : Plane) (L : ι → Plane)
    (htr : ∀ i ∈ I, det r (L i) ≠ 0) (a β : ℝ) (b Q : ι → ℝ) :
    (∑ i ∈ I, eval (L i) (row r (a + β)) * Q i) +
      (∑ i ∈ I, eval r (col r (L i) (a + β) (b i + β)) * Q i) = 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← add_mul, (center_motion (htr i hi) a (b i) β).2.2, zero_mul]

/-! ## The coordinate factors and the frequency partition of §6.3 -/

section Frequency

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fourier multiplier of the product of the selected partial derivatives. -/
def symbol (P : Finset V) (v : V → ℝ) : ℂ :=
  ∏ i ∈ P, 2 * (π : ℂ) * Complex.I * (v i : ℂ)

/-- The selected coordinates have variance one and the others variance two. -/
def decay (P : Finset V) (v : V → ℝ) : ℝ :=
  2 * π ^ 2 * (∑ i ∈ P, v i ^ 2) + 4 * π ^ 2 * ∑ i ∈ Pᶜ, v i ^ 2

def q (P : Finset V) (v : V → ℝ) : ℂ :=
  symbol P v * Complex.exp (-(decay P v : ℂ))

def piece (χ : (V → ℝ) → ℂ) (j : ℕ) (v : V → ℝ) : ℂ :=
  if j = 0 then χ v else χ v - χ ((2 : ℝ) • v)

/-- Here `ψ` is the Fourier transform of the mixed primitive. This formula
extends the quotient even where the denominator `q P v` vanishes. -/
def coefficient (P : Finset V) (χ ψ : (V → ℝ) → ℂ) (j : ℕ) (v : V → ℝ) : ℂ :=
  piece χ j v * ((2 : ℂ) ^ j) ^ P.card * ψ (((2 : ℝ) ^ j) • v) *
    Complex.exp (decay P v : ℂ)

omit [Fintype V] [DecidableEq V] in
theorem symbol_dilate (P : Finset V) (j : ℕ) (v : V → ℝ) :
    symbol P (((2 : ℝ) ^ j) • v) = ((2 : ℂ) ^ j) ^ P.card * symbol P v := by
  unfold symbol
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring

theorem coefficient_continuous (P : Finset V) {χ ψ : (V → ℝ) → ℂ}
    (hχ : Continuous χ) (hψ : Continuous ψ) (j : ℕ) :
    Continuous (coefficient P χ ψ j) := by
  have hd : Continuous (decay P) := by
    unfold decay
    fun_prop
  have hp : Continuous (piece χ j) := by
    unfold piece
    by_cases hj : j = 0
    · simpa only [hj, ite_true] using hχ
    · simp only [ite_eq_right hj]
      fun_prop
  unfold coefficient
  fun_prop

theorem coefficient_identity (P : Finset V) {φ ψ : (V → ℝ) → ℂ}
    (hφ : ∀ w, φ w = symbol P w * ψ w) (χ : (V → ℝ) → ℂ) (j : ℕ) (v : V → ℝ) :
    q P v * coefficient P χ ψ j v = piece χ j v * φ (((2 : ℝ) ^ j) • v) := by
  rw [hφ, symbol_dilate, q, coefficient, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]

/-- The frequency `tⱼ ξ` with `tⱼ = 2⁻ʲ T`. -/
def freq (T : ℝ) (ξ : V → ℝ) (j : ℕ) : V → ℝ :=
  (((2 : ℝ)⁻¹) ^ j * T) • ξ

omit [Fintype V] [DecidableEq V] in
theorem freq_rescale (T : ℝ) (ξ : V → ℝ) (j : ℕ) :
    ((2 : ℝ) ^ j) • freq T ξ j = T • ξ := by
  unfold freq
  rw [smul_smul, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

omit [Fintype V] [DecidableEq V] in
theorem freq_step (T : ℝ) (ξ : V → ℝ) (j : ℕ) :
    (2 : ℝ) • freq T ξ (j + 1) = freq T ξ j := by
  unfold freq
  rw [smul_smul, pow_succ]
  congr 1
  ring

/-- Finite telescoping without a nonvanishing hypothesis on `q`. -/
theorem frequency_partition (P : Finset V) {φ ψ : (V → ℝ) → ℂ}
    (hφ : ∀ w, φ w = symbol P w * ψ w) (χ : (V → ℝ) → ℂ) (T : ℝ) (ξ : V → ℝ)
    (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), q P (freq T ξ j) * coefficient P χ ψ j (freq T ξ j)) =
      χ (freq T ξ J) * φ (T • ξ) := by
  induction J with
  | zero =>
    rw [Finset.sum_range_one, coefficient_identity P hφ, freq_rescale]
    simp [piece]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, coefficient_identity P hφ, freq_rescale,
      piece, ite_eq_right (Nat.succ_ne_zero J), freq_step]
    ring

/-- At each fixed frequency the partial sums eventually equal `φ (T • ξ)`.
This statement concerns pointwise Fourier frequencies, without a claim about
convergence in the spatial `L¹` norm. -/
theorem frequency_eventually (P : Finset V) {φ ψ χ : (V → ℝ) → ℂ}
    (hφ : ∀ w, φ w = symbol P w * ψ w) (hχ : ∀ᶠ v in 𝓝 0, χ v = 1)
    (T : ℝ) (ξ : V → ℝ) :
    ∀ᶠ J : ℕ in atTop,
      (∑ j ∈ Finset.range (J + 1), q P (freq T ξ j) * coefficient P χ ψ j (freq T ξ j)) =
        φ (T • ξ) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have ht : Tendsto (freq T ξ) atTop (𝓝 0) := by
    unfold freq
    simpa only [zero_mul, zero_smul] using (hpow.mul_const T).smul_const ξ
  filter_upwards [ht.eventually hχ] with J hJ
  rw [frequency_partition P hφ, hJ, one_mul]

end Frequency

/-! ## The Gaussian mixture majorant of §6.3 -/

section Mixtures

open MeasureTheory Set

/-- Uniform one-dimensional lower constant on a dyadic window of variances. -/
def windowConstant : ℝ := Real.exp (-(1 : ℝ) / 2) / √(4 * π)

theorem windowConstant_pos : 0 < windowConstant := by
  unfold windowConstant
  positivity

theorem g_window {R t β x : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hβ : β ∈ Ioc (R ^ 2) (2 * R ^ 2)) (hx : |x| ≤ R * t) :
    windowConstant / (R * t) ≤ g (β * t ^ 2) x := by
  have hb : 0 < β := (sq_pos_of_pos hR).trans hβ.1
  have hx' : x ^ 2 ≤ β * t ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs, mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hβ.1.le (sq_nonneg t))
  have hnum : Real.exp (-(1 : ℝ) / 2) ≤ Real.exp (-(x ^ 2) / (2 * (β * t ^ 2))) := by
    rw [Real.exp_le_exp, le_div_iff₀ (by positivity)]
    linarith
  have hden : √(2 * π * (β * t ^ 2)) ≤ √(4 * π) * (R * t) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    have h := mul_le_mul_of_nonneg_left hβ.2 (by positivity : 0 ≤ π * t ^ 2)
    linarith
  unfold windowConstant g
  rw [div_div]
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

variable {V : Type*} [Fintype V]

/-- The factor `1 / β` in the measure has been combined with `β⁻ᴬ`. -/
def mixture (A : ℕ) (t : ℝ) (y : V → ℝ) (β : ℝ) : ℝ :=
  (∏ i, g (β * t ^ 2) (y i)) / β ^ (A + 1)

theorem mixture_nonneg (A : ℕ) {t : ℝ} (ht : 0 < t) (y : V → ℝ) {β : ℝ} (hb : 0 < β) :
    0 ≤ mixture A t y β := by
  unfold mixture
  exact div_nonneg (Finset.prod_nonneg fun i _ => (g_pos (by positivity) (y i)).le)
    (by positivity)

theorem mixture_integrable {A : ℕ} (hA : 0 < A) {t : ℝ} (ht : 0 < t) (y : V → ℝ) :
    IntegrableOn (mixture A t y) (Ioi 1) := by
  let c := 1 / √(2 * π * t ^ 2)
  have hc : 0 < c := by unfold c; positivity
  have he : -((A + 1 : ℕ) : ℝ) < -1 := by
    have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
    push_cast
    linarith
  have hm := (integrableOn_Ioi_rpow_of_lt he (by norm_num : (0 : ℝ) < 1)).const_mul
    (c ^ Fintype.card V)
  refine hm.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold mixture g
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with β hβ
  have hb : 0 < β := zero_lt_one.trans hβ
  have hg (i : V) : g (β * t ^ 2) (y i) ≤ c := by
    unfold g c
    refine div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr ?_) (by positivity) ?_
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    · apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hβ.le) (by positivity)
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => (g_pos (by positivity : 0 < β * t ^ 2) (y i)).le) (fun i _ => hg i)
  rw [Finset.prod_const, Finset.card_univ] at hprod
  rw [Real.norm_eq_abs, abs_of_nonneg (mixture_nonneg A ht y hb),
    Real.rpow_neg hb.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hprod (by positivity)

/-- Quantitative version of the variance majorization. For `R = 1 + ‖y‖ / t`
the window of integration is `R² < β ≤ 2R²`. A decay exponent `2A+N` already
suffices for this step, where `A` is any positive integer. -/
theorem mixture_dominates {A : ℕ} (hA : 0 < A) {t : ℝ} (ht : 0 < t) (y : V → ℝ) :
    windowConstant ^ Fintype.card V /
        (2 ^ (A + 1) * t ^ Fintype.card V * (1 + ‖y‖ / t) ^ (2 * A + Fintype.card V)) ≤
      ∫ β in Ioi (1 : ℝ), mixture A t y β := by
  let R := 1 + ‖y‖ / t
  have hR₁ : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hW : Ioc (R ^ 2) (2 * R ^ 2) ⊆ Ioi 1 :=
    fun _ h => lt_of_le_of_lt (one_le_pow₀ hR₁) h.1
  let K := (windowConstant / (R * t)) ^ Fintype.card V / (2 * R ^ 2) ^ (A + 1)
  have hpos := windowConstant_pos
  have hl (β : ℝ) (hβ : β ∈ Ioc (R ^ 2) (2 * R ^ 2)) : K ≤ mixture A t y β := by
    have hb : 0 < β := (sq_pos_of_pos hR).trans hβ.1
    have hx (i : V) : |y i| ≤ R * t := by
      rw [← Real.norm_eq_abs]
      refine (norm_le_pi_norm y i).trans ?_
      unfold R
      rw [add_mul, div_mul_cancel₀ _ ht.ne']
      exact le_add_of_nonneg_left (by positivity)
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => (by positivity : 0 ≤ windowConstant / (R * t)))
      (fun i _ => g_window hR ht hβ (hx i))
    rw [Finset.prod_const, Finset.card_univ] at hprod
    exact div_le_div₀ (Finset.prod_nonneg fun i _ => (g_pos (by positivity) (y i)).le)
      hprod (by positivity) (pow_le_pow_left₀ hb.le hβ.2 _)
  have hi := mixture_integrable hA ht y
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 1)] mixture A t y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with β hβ
    exact mixture_nonneg A ht y (zero_lt_one.trans hβ)
  refine le_trans ?_ (setIntegral_mono_set hi hn hW.eventuallySubset)
  refine le_trans ?_ (setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
    (hi.mono_set hW) measurableSet_Ioc hl)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by nlinarith [sq_nonneg R]),
    smul_eq_mul, show 2 * R ^ 2 - R ^ 2 = R ^ 2 by ring]
  apply le_of_eq
  change _ / (2 ^ (A + 1) * t ^ Fintype.card V * R ^ (2 * A + Fintype.card V)) = R ^ 2 * K
  unfold K
  rw [div_pow, mul_pow, mul_pow, pow_add R, pow_mul R, pow_succ (R ^ 2)]
  field_simp

end Mixtures


/-! ## The random shifts in the center-plane argument

The following statements concern `β > 0`. At zero variance the paper uses
a point mass and omits the derivatives of the shift density. -/

section Shifts

open MeasureTheory ProbabilityTheory

theorem g_pdf {s : ℝ} (hs : 0 < s) : g s = gaussianPDFReal 0 ⟨s, hs.le⟩ := by
  funext x
  simp only [g, gaussianPDFReal, sub_zero]
  rw [div_eq_inv_mul]
  rfl

theorem g_mass {s : ℝ} (hs : 0 < s) : (∫ x, g s x) = 1 := by
  rw [g_pdf hs]
  apply integral_gaussianPDFReal_eq_one
  exact ne_of_gt (show 0 < (⟨s, hs.le⟩ : NNReal) from hs)

theorem g_integrable {s : ℝ} (hs : 0 < s) : Integrable (g s) := by
  rw [g_pdf hs]
  exact integrable_gaussianPDFReal _ _

theorem g_spatial_second {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (deriv (g s)) ((x ^ 2 - s) / s ^ 2 * g s x) x := by
  have hf : deriv (g s) = fun u => -u / s * g s u :=
    funext fun u => (g_spatial hs u).deriv
  rw [hf]
  convert ((hasDerivAt_id' x).neg.div_const s).fun_mul (g_spatial hs x) using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Joint density of all the independent Gaussian shifts. -/
def density (β t : ℝ) (y : V → ℝ) : ℝ := ∏ i, g (β * t ^ 2) (y i)

theorem density_slice (β t : ℝ) (y : V → ℝ) (i : V) :
    (fun u => density β t (Function.update y i u)) =
      fun u => (∏ j ∈ Finset.univ.erase i, g (β * t ^ 2) (y j)) * g (β * t ^ 2) u := by
  funext u
  unfold density
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem density_slice_deriv {β t : ℝ} (hb : 0 < β) (ht : 0 < t) (y : V → ℝ) (i : V) :
    deriv (fun u => density β t (Function.update y i u)) =
      fun u => (∏ j ∈ Finset.univ.erase i, g (β * t ^ 2) (y j)) * deriv (g (β * t ^ 2)) u := by
  have hs : 0 < β * t ^ 2 := by positivity
  rw [density_slice]
  funext u
  exact deriv_const_mul _ (g_spatial hs u).differentiableAt

/-- The equation `t ∂ₜ d = β t² Δᵧ d`, with the Laplacian spelled out as
a sum of univariate second derivatives. -/
theorem density_heat {β t : ℝ} (hb : 0 < β) (ht : 0 < t) (y : V → ℝ) :
    t * deriv (fun u => density β u y) t =
      β * t ^ 2 * ∑ i, deriv (deriv (fun u => density β t (Function.update y i u))) (y i) := by
  have hs : 0 < β * t ^ 2 := by positivity
  have hc (i : V) : DifferentiableAt ℝ (fun u => g (β * u ^ 2) (y i)) t := by
    have H := ((g_variance hs (y i)).comp t (((hasDerivAt_id' t).fun_pow 2).const_mul β)).differentiableAt
    exact H
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i u => g (β * u ^ 2) (y i))
    (f' := fun i => deriv (fun u => g (β * u ^ 2) (y i)) t)
    (fun i _ => (hc i).hasDerivAt)
  change t * deriv (fun u => ∏ i, g (β * u ^ 2) (y i)) t = _
  rw [hprod.deriv, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hg := gaussian_heat hb ht (y i) 0
  rw [g_center_second hs] at hg
  simp only [sub_zero] at hg
  rw [density_slice_deriv hb ht, deriv_const_mul _ (g_spatial_second hs _).differentiableAt,
    (g_spatial_second hs _).deriv, smul_eq_mul, ← mul_assoc, mul_comm t,
    mul_assoc, hg]
  ring

theorem derivative_majorant {β t : ℝ} (hb : 0 < β) (ht : 0 < t) (x : ℝ) :
    |β * t * deriv (g (β * t ^ 2)) x| ≤ √β * √2 * g (2 * (β * t ^ 2)) x := by
  have ht' : 0 < √β * t := by positivity
  have hsq : (√β * t) ^ 2 = β * t ^ 2 := by rw [mul_pow, Real.sq_sqrt hb.le]
  have h₁ := odd_multiplier_bound ht' x
  rw [abs_div, abs_of_pos (g_pos (by positivity) x), div_le_iff₀ (g_pos (by positivity) x),
    h, Real.sqrt_sq ht'.le, hsq] at h₁
  rw [show β * t = √β * (√β * t) by rw [← mul_assoc, Real.mul_self_sqrt hb.le],
    mul_assoc, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc (√β) (√2)]
  exact mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)

/-- The shift derivative estimate used in the noise identity. This also proves integrability
before using the Bochner integral. -/
theorem density_derivative_L1 {β t : ℝ} (hb : 0 < β) (ht : 0 < t) (i : V) :
    let D := fun y : V → ℝ =>
      β * t * deriv (fun u => density β t (Function.update y i u)) (y i)
    Integrable D ∧ (∫ y, |D y|) ≤ √β * √2 := by
  intro D
  let s := β * t ^ 2
  have hs : 0 < s := by unfold s; positivity
  let w := fun j : V => if j = i then 2 * s else s
  have hw (j : V) : 0 < w j := by unfold w; split <;> positivity
  let H := fun y : V → ℝ => ∏ j, g (w j) (y j)
  have ih : Integrable H := Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun j => g (w j)) fun j => g_integrable (hw j)
  have mh : (∫ y, H y) = 1 := by
    unfold H
    rw [integral_fintype_prod_volume_eq_prod (fun j => g (w j))]
    exact Finset.prod_eq_one fun j _ => g_mass (hw j)
  have bound (y : V → ℝ) : |D y| ≤ √β * √2 * H y := by
    let K := ∏ j ∈ Finset.univ.erase i, g s (y j)
    have hK : 0 ≤ K := Finset.prod_nonneg fun j _ => (g_pos hs (y j)).le
    have hu : H y = K * g (2 * s) (y i) := by
      unfold H
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), show w i = 2 * s by simp [w]]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by simp [w, (Finset.mem_erase.mp hj).1]
    unfold D
    rw [density_slice_deriv hb ht, hu]
    change |β * t * (K * deriv (g s) (y i))| ≤ _
    rw [mul_left_comm, abs_mul, abs_of_nonneg hK, mul_left_comm (√β * √2)]
    exact mul_le_mul_of_nonneg_left (derivative_majorant hb ht (y i)) hK
  have ider : Integrable D := by
    refine (ih.const_mul (√β * √2)).mono' ?_ (ae_of_all _ fun y => ?_)
    · apply Measurable.aestronglyMeasurable
      unfold D
      simp_rw [density_slice_deriv hb ht, (g_spatial (show 0 < β * t ^ 2 by positivity) _).deriv]
      unfold g
      fun_prop
    · exact (Real.norm_eq_abs _).trans_le (bound y)
  refine ⟨ider, (integral_mono ider.abs (ih.const_mul _) bound).trans_eq ?_⟩
  rw [integral_const_mul, mh, mul_one]

end Shifts
end Entangled.Heat
