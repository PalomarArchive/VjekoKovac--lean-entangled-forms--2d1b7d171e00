module

public import Entangled.GridData
public import Entangled.GridSize

/-!
# Size and motion estimates for a real grid test

Use the smallest support for the exceptional edge and the largest support
for the cutoff, as in Sections 2 and 5 of Kovač. The changed alphabet keeps
zero-mass letters. Every normalized edge matrix satisfies Schur's test with
constant one. The exceptional input has the pointwise bound K = 4/τ².

The budget at any level and the total motion up to any depth are bounded by
16 n₀ H². The weighted squared Hilbert–Schmidt size on any edge, including
the rescaled exceptional edge, is bounded by 17 n₀ H² at each level.
-/

@[expose] public noncomputable section
namespace Entangled.Grid.Data
open MeasureTheory Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {q : ℕ} (D : Data G q)

abbrev Letter := Fin q × Fin (D.m+1)
abbrev M := normalizer G D.e D.U D.τ (q := q)
abbrev ρ := μ G D.e D.U D.τ (q := q)
abbrev Z := changed G D.e D.U D.τ (q := q)
def K := 4 / D.τ ^ 2

theorem τ_le_one : D.τ ≤ 1 := D.τ_le.trans (by norm_num)

theorem one_le_H : 1 ≤ D.H := Maximal.H_ge_one D.τ_pos D.τ_le

theorem two_le_K : 2 ≤ D.K := by
  have hp := D.τ_pos
  rw [K, le_div_iff₀ (by positivity)]
  linarith [pow_le_one₀ hp.le D.τ_le_one (n := 2)]

theorem cutoff_area (i : E) : D.τ * areas D.S i ≤ areas D.S D.e / 2 := by
  refine (mul_le_mul_of_nonneg_left (D.greatest i) D.τ_pos.le).trans_eq ?_
  have := D.pos D.f
  rw [τ]
  field_simp

theorem kernel_area (i : E) : (∫ z, kernel D.U i z ∂square) ≤ areas D.S i :=
  kernel_support i D.U (D.unit i) (D.support i)

theorem M_bounds (t : Path V q) : D.τ ≤ D.M t ∧ D.M t ≤ 1 :=
  ⟨Maximal.m_lo _ _ _ _ _, Maximal.m_hi D.hq (kernel_unit _ D.U (D.unit D.e))
    D.τ_pos D.τ_le_one _ _ _⟩

theorem ρ_nonneg (t : Path V q) (i : V) (x : D.Letter) : 0 ≤ D.ρ t i x :=
  μ_nonneg G D.e D.U D.τ_pos t i x

theorem ρ_mass (t : Path V q) (i : V) : ∑ x, D.ρ t i x ≤ 1 :=
  μ_sum G D.e D.U D.hq D.τ_pos t i

theorem Z_real (t : Path V q) (i : E) (x y : D.Letter) : (D.Z t i (x,y)).im = 0 := by
  simp only [Z, changed, Atom.change, input, Complex.mul_im, D.real_input]
  split <;> simp only [Complex.ofReal_im, Complex.one_im, mul_zero, zero_mul, add_zero]

theorem Z_support (t : Path V q) (i : E) (x y : D.Letter) (hx : (x.2,y.2) ∉ D.S i) :
    D.Z t i (x,y) = 0 := by simp [Z, changed, Atom.change, input, D.support i _ hx]

theorem Z_other (t : Path V q) {i : E} (hi : i ≠ D.e) (x y : D.Letter) :
    ‖D.Z t i (x,y)‖ ≤ 1 := by
  rw [Z, changed_other _ _ _ _ _ _ hi]
  exact D.unit i _

theorem Z_bound (t : Path V q) (x y : D.Letter) : ‖D.Z t D.e (x,y)‖ ≤ D.K :=
  changed_bound G D.e D.U D.hq D.τ_pos D.τ_le_one (D.unit D.e) t x y

theorem row_bound (t : Path V q) (i : E) (x : D.Letter) :
    ∑ y, ‖D.Z t i (x,y)‖ * D.ρ t (G.right i) y ≤ 1 := by
  by_cases hi : i = D.e
  · subst i
    exact schur_row G D.e D.U D.hq D.τ_pos t x
  exact le_trans (sum_le_sum fun y _ =>
    mul_le_of_le_one_left (D.ρ_nonneg t _ y) (D.Z_other t hi x y)) (D.ρ_mass t _)

theorem col_bound (t : Path V q) (i : E) (y : D.Letter) :
    ∑ x, ‖D.Z t i (x,y)‖ * D.ρ t (G.left i) x ≤ 1 := by
  by_cases hi : i = D.e
  · subst i
    exact schur_col G D.e D.U D.hq D.τ_pos t y
  exact le_trans (sum_le_sum fun x _ =>
    mul_le_of_le_one_left (D.ρ_nonneg t _ x) (D.Z_other t hi x y)) (D.ρ_mass t _)

/-- Schur's test in the normalized basis, stable under entrywise domination. -/
theorem schur (t : Path V q) (i : E) (Y : D.Letter → D.Letter → ℝ)
    (hY : ∀ x y, |Y x y| ≤ ‖D.Z t i (x,y)‖) :
    Modes.Schur (Atom.matrixOf (D.ρ t (G.left i)) (D.ρ t (G.right i)) Y) 1 := by
  refine Atom.matrix_schur _ _ (D.ρ_nonneg t _) (D.ρ_nonneg t _) Y zero_le_one ?_ ?_
  · intro x
    exact le_trans (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (hY x y) (D.ρ_nonneg _ _ _)) (D.row_bound t i x)
  · intro y
    exact le_trans (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hY x y) (D.ρ_nonneg _ _ _)) (D.col_bound t i y)

theorem schur_real (t : Path V q) (i : E) :
    Modes.Schur (Atom.matrixOf (D.ρ t (G.left i)) (D.ρ t (G.right i))
      (fun x y => (D.Z t i (x,y)).re)) 1 :=
  D.schur t i _ (fun _ _ => Complex.abs_re_le_norm _)

theorem budget_bound (n : ℕ) :
    level D.w n [] (budget G D.e D.U D.τ) ≤ 16 * D.H ^ 2 * areas D.S D.e :=
  budget_level G D.e D.U D.hq D.law D.τ_pos D.τ_le (D.unit D.e) (D.support D.e) n

theorem motion_nonneg (t : Path V q) (d : Digit V q) :
    0 ≤ motion G D.e D.U D.τ t d := by
  rw [motion_eq _ _ _ D.hq D.τ_pos D.τ_le_one (D.unit D.e)]
  exact Maximal.motion_nonneg _ _ _ _ _ _

theorem motion_bound (n : ℕ) :
    sumCost D.w n (fun t => ∑ d, D.w t d * motion G D.e D.U D.τ t d)
      ≤ 16 * D.H ^ 2 * areas D.S D.e :=
  motion_sum G D.e D.U D.hq D.law D.τ_pos D.τ_le (D.unit D.e) (D.support D.e) n

/-- The selected signs are centered for the original marginal. -/
theorem center (t : Path V q) (i : V) (hi : i ∈ D.P) :
    (∑ x : D.Letter, ν D.m t i x * (D.σ t i x.1).re) = 0 := by
  have he := congrArg Complex.re (ν_cancel D.hq D.m D.signs t i hi)
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] using he

/-- After normalization the finite graph sum is still real. -/
theorem form_real (t : Path V q) :
    form G D.σ D.m D.U t =
      ((D.M t * ∑ x : V → D.Letter,
        (∏ i, D.ρ t i (x i) * (D.σ t i (x i).1).re) *
          ∏ i, (D.Z t i (x (G.left i),x (G.right i))).re : ℝ) : ℂ) := by
  have hs (i : V) (x : D.Letter) : ((D.σ t i x.1).re : ℂ) = D.σ t i x.1 := by
    simpa [D.real_signs] using Complex.re_add_im (D.σ t i x.1)
  have hz (i : E) (x y : D.Letter) : ((D.Z t i (x,y)).re : ℂ) = D.Z t i (x,y) := by
    simpa [D.Z_real] using Complex.re_add_im (D.Z t i (x,y))
  rw [form_changed G D.e D.U D.τ_pos D.σ t, Atom.total]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_prod, hs, hz]

/-- The area term from the ordinary support is absorbed using the largest
support and the identity τ n* = n₀/2. This applies also at the leaves. -/
theorem hs_bound (i : E) (n : ℕ) (F : Path V q → D.Letter × D.Letter → ℂ)
    (hb : ∀ t z, ‖F t z‖ ≤ 1) (hz : ∀ t z, (z.1.2,z.2.2) ∉ D.S i → F t z = 0) :
    level D.w n [] (fun t => D.M t *
      hsSquared G D.e D.U D.τ t (G.left i) (G.right i) (F t))
      ≤ 17 * D.H ^ 2 * areas D.S D.e := by
  refine (hs_level G D.e D.U D.hq D.law ⟨i,rfl⟩ D.τ_pos D.τ_le
    (D.unit D.e) (D.support D.e) n F hb hz).trans ?_
  change 16 * D.H ^ 2 * areas D.S D.e + D.τ * areas D.S i ≤ _
  have hh : 1 ≤ D.H ^ 2 := one_le_pow₀ D.one_le_H
  linarith only [D.cutoff_area i, D.pos D.e, mul_le_mul_of_nonneg_right hh (D.pos D.e).le]

/-- At the exceptional edge take S/K. -/
theorem hs_exceptional (n : ℕ) :
    level D.w n [] (fun t => D.M t *
      hsSquared G D.e D.U D.τ t (G.left D.e) (G.right D.e)
        (fun z => D.Z t D.e z / (D.K : ℂ)))
      ≤ 17 * D.H ^ 2 * areas D.S D.e := by
  refine D.hs_bound D.e n (fun t z => D.Z t D.e z / (D.K : ℂ)) ?_ ?_
  · rintro t ⟨x,y⟩
    have hk : 0 < D.K := zero_lt_two.trans_le D.two_le_K
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le, div_le_one hk]
    exact D.Z_bound t x y
  · rintro t ⟨x,y⟩ hz
    rw [D.Z_support t D.e x y hz, zero_div]

/-- Every other edge stays unchanged, even if it shares a vertex with e. -/
theorem hs_other (n : ℕ) (i : E) (hi : i ≠ D.e) :
    level D.w n [] (fun t => D.M t *
      hsSquared G D.e D.U D.τ t (G.left i) (G.right i) (D.Z t i))
      ≤ 17 * D.H ^ 2 * areas D.S D.e :=
  D.hs_bound i n (fun t => D.Z t i) (fun t z => D.Z_other t hi z.1 z.2)
    (fun t z => D.Z_support t i z.1 z.2)

end Entangled.Grid.Data
