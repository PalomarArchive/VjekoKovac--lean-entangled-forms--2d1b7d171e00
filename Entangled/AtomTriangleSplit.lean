module

public import Entangled.AtomTriangleMatrix

/-!
# Splitting the outer variables of a finite triangle

One coordinate v is separated from the rest. Choosing the right
endpoint of an exceptional exterior edge puts its two endpoints in
different groups, as required by the weighted estimate. Each displaced
coordinate receives normalized counting measure.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle

open Finset Matrix Function

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
variable (G : Graph V E) (μ : V → D → ℝ) (σ : V → D → ℝ) (F : E → D × D → ℝ)

def ρ (r s t i : V) (a : D) : ℝ :=
  if i = r ∨ i = s ∨ i = t then (Fintype.card D : ℝ)⁻¹ else μ i a

def leftMass (r s t v : V) (x : V → D) : ℝ :=
  ∏ i, if i = v then (Fintype.card D : ℝ)⁻¹ else ρ μ r s t i (x i)

def coeff (r s t v : V) (x : V → D) (y : D) : ℝ :=
  rest G (fun _ _ => 1) σ F r s t (update x v y)

def block [DecidableEq D] (r s t v : V) (x : V → D) (y : D) : Matrix D D ℝ :=
  diagV G σ F r s t (update x v y)

private theorem rho_rest {r s t : V} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (x : V → D) :
    (Fintype.card D : ℝ)⁻¹ ^ 3 * rest G μ σ F r s t x =
    (∏ i, ρ μ r s t i (x i)) * rest G (fun _ _ => 1) σ F r s t x := by
  let c := (Fintype.card D : ℝ)⁻¹
  have he (j : V) : c = ∏ i, if i = j then c else 1 := by simp
  have hc : c^3 = (∏ i, if i = r then c else 1) *
      (∏ i, if i = s then c else 1) * (∏ i, if i = t then c else 1) := by
    rw [← he, ← he, ← he]; ring
  rw [hc, rest, rest, ← mul_assoc, ← mul_assoc (∏ i, ρ μ r s t i (x i))]
  congr 1
  simp only [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases a : i = r
  · subst i; simp [ρ, hrs, hrt, c]
  by_cases b : i = s
  · subst i; simp [ρ, hrs.symm, hst, c]
  by_cases d : i = t
  · subst i; simp [ρ, hrt.symm, hst.symm, c]
  simp [a,b,d,ρ]

private theorem leftMass_update (r s t v : V) (x : V → D) (y : D) :
    (Fintype.card D : ℝ)⁻¹ * (∏ i, ρ μ r s t i (update x v y i)) =
    leftMass μ r s t v x * ρ μ r s t v y := by
  have h (c : ℝ) : c = ∏ i, if i = v then c else 1 := by simp
  rw [h (Fintype.card D : ℝ)⁻¹, h (ρ μ r s t v y), leftMass, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases a : i = v
  · subst i; simp
  simp [a]

theorem factor_modes [Nonempty D] [DecidableEq D] (hμ : ∀ i a, 0 ≤ μ i a)
    {r s t : V} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (v : V) :
    (∑ x : V → D, (∏ i, μ i (x i) * σ i (x i)) *
      ∏ e, F e (x (G.left e), x (G.right e))) =
    Modes.total (leftMass μ r s t v) (ρ μ r s t v) (coeff G σ F r s t v)
      (block G σ F r s t v) (block G σ F s r t v) (block G σ F t r s v)
      (mat G μ F s r) (mat G μ F s t) (mat G μ F r t) := by
  rw [factor_matrix G μ σ F hμ hrs hrt hst]
  conv_lhs => arg 2; rw [split_one v]
  simp only [Modes.total, Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_left_comm, ← mul_assoc ((Fintype.card D : ℝ)⁻¹ ^ 3),
    rho_rest G μ σ F hrs hrt hst, ← mul_assoc, ← mul_assoc, leftMass_update]
  unfold coeff block
  ring

omit [Fintype V] in
theorem rho_nonneg (hμ : ∀ i a, 0 ≤ μ i a) (r s t i : V) (a : D) :
    0 ≤ ρ μ r s t i a := by
  unfold ρ
  split
  · positivity
  exact hμ i a

theorem leftMass_nonneg (hμ : ∀ i a, 0 ≤ μ i a) (r s t v : V) (x : V → D) :
    0 ≤ leftMass μ r s t v x := by
  refine prod_nonneg fun i _ => ?_
  split
  · positivity
  exact rho_nonneg μ hμ _ _ _ _ _

/-- An exact marginal formula for a function depending on a single
coordinate of the first factor. -/
theorem marginal {r s t u v : V} (huv : u ≠ v) (f : D → ℝ) :
    (∑ x, leftMass μ r s t v x * f (x u)) =
    ∏ i, ∑ z, if i = u then ρ μ r s t i z * f z
      else if i = v then (Fintype.card D : ℝ)⁻¹ else ρ μ r s t i z := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  have h : f (x u) = ∏ i, if i = u then f (x i) else 1 := by simp
  rw [h, leftMass, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases a : i = u
  · subst i; simp [huv]
  simp [a]

end Entangled.Atom.Triangle
