module

public import Entangled.Atom
public import Entangled.LargeSchur

/-!
# The exceptional edge on a finite alphabet

Equations (2.2)–(2.4) in V. Kovač, *Entangled singular integral forms
associated with undirected graphs*. The change of measure is exact even
when some original atoms have zero mass. The Schur estimates are proved
from the two marginal bounds on the original kernel.
-/

@[expose] public noncomputable section
namespace Entangled.Atom

open Finset Classical

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]

/-- Change just the two endpoint masses, with the original edge order. -/
def reweight (G : Graph V E) (e : E) (μ : V → D → ℝ) (wa wb : D → ℝ)
    (m : ℝ) (i : V) (x : D) : ℝ :=
  μ i x * (if i = G.left e then wa x / m else 1) *
    (if i = G.right e then wb x / m else 1)

/-- The input at the exceptional edge is S. All other inputs are unchanged. -/
def «change» (_G : Graph V E) (e : E) (F : E → D × D → ℂ) (wa wb : D → ℝ)
    (m : ℝ) (j : E) (z : D × D) : ℂ :=
  F j z * (if j = e then ((m / (wa z.1 * wb z.2) : ℝ) : ℂ) else 1)

section Pointwise

variable (G : Graph V E) (e : E) (μ : V → D → ℝ) (F : E → D × D → ℂ)
  (wa wb : D → ℝ) (m : ℝ)

omit [Fintype V] [Fintype D] in
theorem reweight_left (x : D) :
    reweight G e μ wa wb m (G.left e) x = μ (G.left e) x * wa x / m := by
  simp [reweight, G.distinct e, mul_div_assoc]

omit [Fintype V] [Fintype D] in
theorem reweight_right (x : D) :
    reweight G e μ wa wb m (G.right e) x = μ (G.right e) x * wb x / m := by
  simp [reweight, (G.distinct e).symm, mul_div_assoc]

omit [Fintype V] [Fintype D] in
theorem reweight_other {i : V} (ha : i ≠ G.left e) (hb : i ≠ G.right e) (x : D) :
    reweight G e μ wa wb m i x = μ i x := by simp [reweight,ha,hb]

omit [Fintype V] [Fintype D] in
theorem change_other {j : E} (h : j ≠ e) (z : D × D) :
    Atom.change G e F wa wb m j z = F j z := by simp [Atom.change,h]

omit [Fintype V] [Fintype D] in
theorem change_norm (ha : ∀ x, 0 < wa x) (hb : ∀ y, 0 < wb y) (hm : 0 < m) (x y : D) :
    ‖Atom.change G e F wa wb m e (x,y)‖ = ‖F e (x,y)‖ * (m / (wa x * wb y)) := by
  simp only [Atom.change, ite_true, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hm.le (mul_nonneg (ha x).le (hb y).le))]

omit [Fintype V] [Fintype D] in
theorem reweight_nonneg (hμ : ∀ i x, 0 ≤ μ i x)
    (ha : ∀ x, 0 < wa x) (hb : ∀ y, 0 < wb y) (hm : 0 < m) (i : V) (x : D) :
    0 ≤ reweight G e μ wa wb m i x := by
  unfold reweight
  have := hμ i x
  have := ha x
  have := hb x
  split_ifs <;> positivity

end Pointwise

/-- The factor m cancels the denominators at exactly the endpoints of e.
All vertex multipliers are preserved. -/
theorem total_reweight [DecidableEq V] (G : Graph V E) (e : E) (μ : V → D → ℝ) (σ : V → D → ℂ)
    (F : E → D × D → ℂ) (wa wb : D → ℝ) (m : ℝ)
    (ha : ∀ x, 0 < wa x) (hb : ∀ y, 0 < wb y) (hm : 0 < m) :
    total G μ σ F =
      (m : ℂ) * total G (reweight G e μ wa wb m) σ (Atom.change G e F wa wb m) := by
  rw [total, total, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  let a := G.left e
  let b := G.right e
  have hμ : (∏ i, (reweight G e μ wa wb m i (x i) : ℂ) * σ i (x i)) =
      (∏ i, (μ i (x i) : ℂ) * σ i (x i)) * ((wa (x a) / m : ℝ) : ℂ) *
      ((wb (x b) / m : ℝ) : ℂ) := by
    calc
      _ = ∏ i, (((μ i (x i) : ℂ) * σ i (x i)) *
          (if i = a then ((wa (x i) / m : ℝ) : ℂ) else 1) *
          (if i = b then ((wb (x i) / m : ℝ) : ℂ) else 1)) := by
        apply prod_congr rfl
        intro i _
        simp only [reweight, Complex.ofReal_mul, apply_ite Complex.ofReal,
          Complex.ofReal_one, a, b]
        ring
      _ = _ := by rw [prod_mul_distrib, prod_mul_distrib, Fintype.prod_ite_eq',
        Fintype.prod_ite_eq']
  have hf : (∏ j, Atom.change G e F wa wb m j (x (G.left j),x (G.right j))) =
      (∏ j, F j (x (G.left j),x (G.right j))) * ((m / (wa (x a) * wb (x b)) : ℝ) : ℂ) := by
    unfold Atom.change
    rw [prod_mul_distrib, Fintype.prod_ite_eq']
  rw [hμ,hf]
  have h₀ : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₁ : (wa (x a) : ℂ) ≠ 0 := by exact_mod_cast (ha _).ne'
  have h₂ : (wb (x b) : ℂ) ≠ 0 := by exact_mod_cast (hb _).ne'
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_mul]
  field_simp

omit [Fintype V] in
/-- Uniform mass bounds in (2.2). The bound B can also cover enlarged
Gaussian measures or a refinement with frozen parent weights. -/
theorem mass_reweight (G : Graph V E) (e : E) (μ : V → D → ℝ)
    (wa wb : D → ℝ) (m : ℝ) (hm : 0 < m) {B : ℝ}
    (hμ : ∀ i, ∑ x, μ i x ≤ B)
    (ha : ∑ x, μ (G.left e) x * wa x ≤ B * m)
    (hb : ∑ x, μ (G.right e) x * wb x ≤ B * m) (i : V) :
    ∑ x, reweight G e μ wa wb m i x ≤ B := by
  by_cases hi : i = G.left e
  · subst i
    simp_rw [reweight_left]
    rw [← sum_div, div_le_iff₀ hm]
    exact ha
  by_cases hj : i = G.right e
  · subst i
    simp_rw [reweight_right]
    rw [← sum_div, div_le_iff₀ hm]
    exact hb
  simp_rw [reweight_other _ _ _ _ _ _ hi hj]
  exact hμ i

omit [Fintype V] in
theorem schur_row (G : Graph V E) (e : E) (μ : V → D → ℝ) (F : E → D × D → ℂ)
    (wa wb : D → ℝ) (m : ℝ)
    (ha : ∀ x, 0 < wa x) (hb : ∀ y, 0 < wb y) (hm : 0 < m) {B : ℝ}
    (h : ∀ x, ∑ y, ‖F e (x,y)‖ * μ (G.right e) y ≤ B * wa x) (x : D) :
    ∑ y, ‖Atom.change G e F wa wb m e (x,y)‖ * reweight G e μ wa wb m (G.right e) y ≤ B := by
  have he (y : D) : ‖Atom.change G e F wa wb m e (x,y)‖ *
      reweight G e μ wa wb m (G.right e) y = ‖F e (x,y)‖ * μ (G.right e) y / wa x := by
    rw [change_norm G e F wa wb m ha hb hm, reweight_right]
    have := ha x
    have := hb y
    field_simp
  simp_rw [he]
  rw [← sum_div, div_le_iff₀ (ha x)]
  exact h x

omit [Fintype V] in
theorem schur_col (G : Graph V E) (e : E) (μ : V → D → ℝ) (F : E → D × D → ℂ)
    (wa wb : D → ℝ) (m : ℝ)
    (ha : ∀ x, 0 < wa x) (hb : ∀ y, 0 < wb y) (hm : 0 < m) {B : ℝ}
    (h : ∀ y, ∑ x, ‖F e (x,y)‖ * μ (G.left e) x ≤ B * wb y) (y : D) :
    ∑ x, ‖Atom.change G e F wa wb m e (x,y)‖ * reweight G e μ wa wb m (G.left e) x ≤ B := by
  have he (x : D) : ‖Atom.change G e F wa wb m e (x,y)‖ *
      reweight G e μ wa wb m (G.left e) x = ‖F e (x,y)‖ * μ (G.left e) x / wb y := by
    rw [change_norm G e F wa wb m ha hb hm, reweight_left]
    have := ha x
    have := hb y
    field_simp
  simp_rw [he]
  rw [← sum_div, div_le_iff₀ (hb y)]
  exact h y

omit [Fintype V] [Fintype D] in
/-- With floors τ/2 and m ≤ 1 one can take K = 4/τ². -/
theorem change_bound (G : Graph V E) (e : E) (F : E → D × D → ℂ)
    (wa wb : D → ℝ) (m : ℝ) {τ : ℝ} (ht : 0 < τ)
    (ha : ∀ x, τ / 2 ≤ wa x) (hb : ∀ y, τ / 2 ≤ wb y) (hm : 0 < m) (hu : m ≤ 1)
    (hF : ∀ z, ‖F e z‖ ≤ 1) (x y : D) :
    ‖Atom.change G e F wa wb m e (x,y)‖ ≤ 4 / τ ^ 2 := by
  have h₀ : 0 < τ / 2 := by positivity
  have h₁ := h₀.trans_le (ha x)
  have h₂ := h₀.trans_le (hb y)
  rw [change_norm G e F wa wb m (fun i => h₀.trans_le (ha i))
    (fun j => h₀.trans_le (hb j)) hm, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul (ha x) (hb y) h₀.le h₁.le
  have hf := mul_le_of_le_one_left hm.le (hF (x,y))
  nlinarith only [he, mul_le_mul_of_nonneg_right (hf.trans hu) (sq_nonneg τ)]

/-- Use a strictly positive Schur weight at a zero atom. Its matrix
row or column vanishes, so this convention cannot increase the row sum. -/
def root (x : ℝ) : ℝ := if 0 < x then Real.sqrt x else 1

theorem root_pos (x : ℝ) : 0 < root x := by
  unfold root
  split
  · exact Real.sqrt_pos.mpr ‹_›
  · exact zero_lt_one

theorem sqrt_root {x : ℝ} (h : 0 ≤ x) : Real.sqrt x * root x = x := by
  rcases h.eq_or_lt with h|h
  · simp [← h]
  · rw [root, ite_eq_left h, Real.mul_self_sqrt h.le]

theorem sqrt_le_root {x : ℝ} (h : 0 ≤ x) : Real.sqrt x ≤ root x := by
  rcases h.eq_or_lt with h|h
  · simp [← h, root]
  · rw [root, ite_eq_left h]

/-- Matrix of a real kernel using the square roots of the two masses.
Rows and columns of zero mass are retained as zero rows and columns. -/
def matrixOf (u v : D → ℝ) (Z : D → D → ℝ) : Matrix D D ℝ :=
  Matrix.of fun x y => Real.sqrt (u x) * Z x y * Real.sqrt (v y)

theorem matrix_schur (u v : D → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (Z : D → D → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ x, ∑ y, |Z x y| * v y ≤ B)
    (hc : ∀ y, ∑ x, |Z x y| * u x ≤ B) :
    Modes.Schur (matrixOf u v Z) B := by
  refine ⟨hB,root ∘ u,root ∘ v,fun _ => root_pos _,fun _ => root_pos _,?_,?_⟩
  · intro x
    apply le_trans _ (mul_le_mul (hr x) (sqrt_le_root (hu x)) (Real.sqrt_nonneg _) hB)
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro y _
    rw [matrixOf, Matrix.of_apply, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _), Function.comp_apply, mul_assoc, sqrt_root (hv y)]
    exact le_of_eq (by ring)
  · intro y
    apply le_trans _ (mul_le_mul (hc y) (sqrt_le_root (hv y)) (Real.sqrt_nonneg _) hB)
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro x _
    rw [matrixOf, Matrix.of_apply, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _), Function.comp_apply]
    apply le_of_eq
    calc
      _ = |Z x y| * (Real.sqrt (u x) * root (u x)) * Real.sqrt (v y) := by ring
      _ = _ := by rw [sqrt_root (hu x)]

omit [Fintype V] in
/-- Schur on normalized cells for either the real or the imaginary part,
or any real kernel dominated by the modulus of the new exceptional edge. -/
theorem schur_reweighted_matrix (G : Graph V E) (e : E)
    (μ : V → D → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (F : E → D × D → ℂ)
    (wa wb : D → ℝ) (m : ℝ)
    (ha : ∀ x, 0 < wa x) (hb : ∀ y, 0 < wb y) (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ x, ∑ y, ‖F e (x,y)‖ * μ (G.right e) y ≤ B * wa x)
    (hc : ∀ y, ∑ x, ‖F e (x,y)‖ * μ (G.left e) x ≤ B * wb y)
    (Z : D → D → ℝ) (hZ : ∀ x y, |Z x y| ≤ ‖Atom.change G e F wa wb m e (x,y)‖) :
    Modes.Schur (matrixOf (reweight G e μ wa wb m (G.left e))
      (reweight G e μ wa wb m (G.right e)) Z) B := by
  have hp := reweight_nonneg G e μ wa wb m hμ ha hb hm
  refine matrix_schur _ _ (hp _) (hp _) Z hB ?_ ?_
  · intro x
    apply le_trans _ (schur_row G e μ F wa wb m ha hb hm hr x)
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hZ x y) (hp _ _)
  · intro y
    apply le_trans _ (schur_col G e μ F wa wb m ha hb hm hc y)
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hZ x y) (hp _ _)

end Entangled.Atom
