module

public import Entangled.MoveTraceShift
public import Entangled.MoveLogSize
public import Entangled.EnlargedCells

/-!
# Gaussian first and second variations of the actual product blocks

The line through the array of masses in the direction t times its
centre derivative has an exact cellwise description. A vertex occurring
once in a product contributes one square root on that line. A vertex
absent from a block contributes none. The identities are preserved on
concatenating blocks with the same row.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Reference
open Entangled.Spectral Matrix Finset

variable {V D I J K : Type} [Fintype V] [DecidableEq V] [Fintype D]
    (R : Reference V D) {t δ : ℝ} {p : V → ℝ} {r : V}

/-- Cell average of the reference logarithmic derivative, independent of γ. -/
def Z (t : ℝ) (p : V → ℝ) (i : V) (x : D) : ℝ :=
  cellDirection (R.μ i x) (R.α i) t (p i)

omit [Fintype V] [Fintype D] in
theorem mass_line (ht : 0 < t) (p : V → ℝ) (i j : V) (x : D) (s : ℝ) :
    (R.mass t p + s • (t • R.first t p i)) j x =
      R.mass t p j x * (1 + s * (if j = i then R.Z t p j x else 0)) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mass, first]
  split
  · rw [mul_left_comm t, ← cellDirection_mul (R.le j x) (R.pos j) ht (p j)]
    unfold Z
    ring
  · ring

/-- Smoothness and the entrywise measure variations required by the two chain rules. -/
structure TraceBlock (t : ℝ) (p : V → ℝ) (r : V)
    (F : (V → D → ℝ) → Matrix D J ℝ) (z : V → J → ℝ) : Prop where
  smooth : ∀ x y, ContDiffAt ℝ 2 (fun X => F X x y) (R.mass t p)
  row : ∀ s x y, F (R.mass t p + s • (t • R.first t p r)) x y =
    Real.sqrt (1 + s * R.Z t p r x) * F (R.mass t p) x y
  col : ∀ i, i ≠ r → ∀ s x y, F (R.mass t p + s • (t • R.first t p i)) x y =
    F (R.mass t p) x y * Real.sqrt (1 + s * z i y)

variable [Fintype I]

/-- Column multiplier on the product alphabet. The sum has at most one
nonzero summand when v is injective. -/
def columnZ (t : ℝ) (p : V → ℝ) (v : I → V) (i : V) (y : I → D) :=
  ∑ k, if v k = i then R.Z t p (v k) (y k) else 0

omit [Fintype V] [Fintype D] in
theorem columnZ_sqrt {v : I → V} (hv : Function.Injective v) (i : V) (y : I → D) (s : ℝ) :
    (∏ k, Real.sqrt (1 + s * (if v k = i then R.Z t p (v k) (y k) else 0))) =
      Real.sqrt (1 + s * R.columnZ t p v i y) := by
  unfold columnZ
  by_cases hh : ∃ k, v k = i
  · obtain ⟨k, rfl⟩ := hh
    rw [prod_eq_single k (fun j _ hj => by simp [hv.ne hj]) (by simp),
        sum_eq_single k (fun j _ hj => by simp [hv.ne hj]) (by simp)]
  · push Not at hh
    simp [hh]

theorem traceBlock_massBlock (ht : 0 < t) (hm : ∀ i x, 0 < R.mass t p i x)
    {v : I → V} (hv : Function.Injective v) (hr : ∀ k, v k ≠ r)
    (K : I → D → D → ℝ) :
    R.TraceBlock t p r (fun X => massBlock (X r) (fun k => X (v k)) K)
      (R.columnZ t p v) := by
  have hc (i : V) (x : D) : ContDiffAt ℝ 2
      (fun X : V → D → ℝ => Real.sqrt (X i x)) (R.mass t p) := by
    exact ContDiffAt.sqrt (by fun_prop) (hm i x).ne'
  constructor
  · intro x y
    simp only [massBlock, Matrix.of_apply]
    exact ((hc r x).mul contDiffAt_const).mul (contDiffAt_prod fun k _ => hc (v k) (y k))
  · intro s x y
    simp only [massBlock, Matrix.of_apply, R.mass_line ht, hr, ite_true, ite_false, mul_zero,
      add_zero, mul_one, Real.sqrt_mul (hm _ _).le]
    ring
  · intro i hi s x y
    simp only [massBlock, Matrix.of_apply, R.mass_line ht, Ne.symm hi, ite_false, mul_zero,
      add_zero, mul_one, Real.sqrt_mul (hm _ _).le, prod_mul_distrib]
    simp only [R.columnZ_sqrt hv, mul_assoc]

namespace TraceBlock

variable {R : Reference V D} {F : (V → D → ℝ) → Matrix D J ℝ} {z : V → J → ℝ}
    (h : R.TraceBlock t p r F z)
include h

theorem join {G : (V → D → ℝ) → Matrix D K ℝ} {w : V → K → ℝ}
    (g : R.TraceBlock t p r G w) :
    R.TraceBlock t p r (fun X => (F X).fromCols (G X))
      (fun i => Sum.elim (z i) (w i)) where
  smooth := by rintro x (y|y); exact h.smooth x y; exact g.smooth x y
  row := by rintro s x (y|y); exact h.row s x y; exact g.row s x y
  col := by rintro i hi s x (y|y); exact h.col i hi s x y; exact g.col i hi s x y

variable [DecidableEq D] [Fintype J]

theorem contDiffAt (hd : 0 < δ) :
    ContDiffAt ℝ 2 (fun X => potential δ (F X)) (R.mass t p) := by
  apply potential_contDiffAt hd
  intro x y
  simp only [Matrix.mul_apply, transpose_apply]
  exact ContDiffAt.sum fun j _ => (h.smooth x j).mul (h.smooth y j)

variable [DecidableEq J]

theorem A_Q_row (hd : 0 < δ) :
    let M := F (R.mass t p)
    R.A (fun X => potential δ (F X)) t p r = logPair δ Mᵀ (corr Mᵀ (R.Z t p r)) ∧
      R.Q (fun X => potential δ (F X)) t p r r = gramHessian δ Mᵀ (corr Mᵀ (R.Z t p r)) := by
  intro M
  refine R.A_Q_potential_row hd (h.contDiffAt hd) M (R.Z t p r)
    (Filter.Eventually.of_forall fun s => ?_)
  apply congrArg (potential δ)
  ext x y
  rw [weightedRows_entry]
  exact h.row s x y

theorem A_Q_column (hd : 0 < δ) (i : V) (hi : i ≠ r) :
    let M := F (R.mass t p)
    R.A (fun X => potential δ (F X)) t p i = logPair δ M (corr M (z i)) ∧
      R.Q (fun X => potential δ (F X)) t p i i = gramHessian δ M (corr M (z i)) := by
  intro M
  refine R.A_Q_potential_column hd (h.contDiffAt hd) M (z i)
    (Filter.Eventually.of_forall fun s => ?_)
  apply congrArg (potential δ)
  ext x y
  rw [weightedColumns, mul_diagonal]
  exact h.col i hi s x y

end TraceBlock

end Entangled.ContinuousGrid.Reference
