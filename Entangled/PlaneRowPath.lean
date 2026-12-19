module

public import Entangled.PlaneRowEdge
public import Entangled.PlaneRowTrace
public import Entangled.PlaneRowRecovery

/-!
# The exceptional kernel in the switched cell basis

The two orientations use transposed versions of the same normalized
matrix. Their squared operator norms are bounded by D² with D = 4⁸.
For the auxiliary trace logarithm use S/K, whose energy is also at
most D². These bounds are independent of K.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Spectral Matrix Set Real Finset

variable {V E D : Type} [Fintype E] {G : Graph V E} {e : E}
    {m n : ℕ} {τ t B : ℝ} {p α : V → ℝ} {U : E → Fin (m+1) × Fin (m+1) → ℂ}

theorem matrixOf_size [Fintype D] {μ ν : D → ℝ} (hm : ∀ i, 0 ≤ μ i) (hn : ∀ i, 0 ≤ ν i)
    (hu : ∑ i, μ i ≤ B) (hv : ∑ i, ν i ≤ B) {F : D → D → ℝ} (hf : ∀ i j, |F i j| ≤ 1) :
    energy (Atom.matrixOf μ ν F) ≤ B^2 := by
  rw [matrixOf_energy hm hn, sq]
  have hb : 0 ≤ B := (sum_nonneg fun i _ => hm i).trans hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hb)
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_trans ?_ hv) (hm i)
  refine sum_le_sum fun j _ => mul_le_of_le_one_left (hn j) ?_
  simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i j) 2

namespace ShiftWeights

variable (W : ShiftWeights G e U n t p τ B)

theorem path_scaled_eq (K : ℝ) :
    K⁻¹ • W.pathMatrix α =
      Atom.matrixOf (W.massAt α (G.left e)) (W.massAt α (G.right e)) (W.boundedAt K e) := by
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, pathMatrix, Atom.matrixOf, Matrix.of_apply,
    pathKernel, boundedAt, ite_true]
  ring

/-- The kernel in the orientation with the chosen endpoint as row. -/
def pathOriented (rev : Bool) :=
  if rev then Function.swap W.pathKernel else W.pathKernel

def pathOp (rev : Bool) (X : V → Fin (m+2) → ℝ) :=
  Atom.matrixOf (X (if rev then G.right e else G.left e))
    (X (if rev then G.left e else G.right e)) (W.pathOriented rev)

theorem pathOp_massAt (rev : Bool) :
    W.pathOp rev (W.massAt α) = if rev then (W.pathMatrix α)ᵀ else W.pathMatrix α := by
  cases rev
  · rfl
  · ext x y
    simp only [pathOp, pathOriented, pathMatrix, ite_true, transpose_apply, Atom.matrixOf,
      Matrix.of_apply, Function.swap]
    ring

theorem path_ne (G : Graph V E) (e : E) (rev : Bool) :
    (if rev then G.left e else G.right e) ≠ (if rev then G.right e else G.left e) := by
  cases rev
  · exact (G.distinct e).symm
  · exact G.distinct e

theorem path_same (rev : Bool) :
    let r := if rev then G.right e else G.left e
    SameColumns (W.μ r) (W.massAt (rowVariance r) r)
      (W.pathOp rev W.μ) (W.pathOp rev (W.massAt (rowVariance r))) :=
  W.same_edge (path_ne G e rev) (W.pathOriented rev)

theorem path_scaled_size (rev : Bool) {K : ℝ} (hk : 4/τ^2 ≤ K)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hc : ∀ i, ∑ x, W.massAt α i x ≤ 4^8) :
    energy (K⁻¹ • (W.pathOp rev (W.massAt α))ᵀ : Matrix _ _ ℝ) ≤ (4^8)^2 := by
  have h : energy (K⁻¹ • W.pathMatrix α) ≤ (4^8)^2 := by
    rw [W.path_scaled_eq]
    exact matrixOf_size (W.massAt_nonneg hα ht _) (W.massAt_nonneg hα ht _)
      (hc _) (hc _) (fun x y => (W.boundedAt_le hk e x y).trans (shiftInput_bound hU e (x,y)))
  rw [W.pathOp_massAt]
  cases rev
  · simp only [Bool.false_eq_true, ite_false, ← transpose_smul, energy_transpose]
    exact h
  · simp only [ite_true, transpose_transpose]
    exact h

end ShiftWeights

theorem pathOp_estimates (G : Graph V E) (e : E)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ) (p : V → ℝ)
    (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hn : 0 < n) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (rev : Bool) :
    let W := coneWeights G e U n p ht hτ hU
    let S := W.pathOp rev (W.massAt α)
    opSq S ((4^8)^2) ∧ opSq Sᵀ ((4^8)^2) := by
  intro W S
  have h := cone_path_schur G e U n p ht hτ hU hα
  have hp (i : V) (x : Fin (m+2)) : 0 < √(W.massAt α i x) :=
    sqrt_pos_of_pos (W.massAt_pos hn hα ht _ _)
  have hl := h.op (hp _) (hp _) (by positivity)
  have hr := h.flip.op (hp _) (hp _) (by positivity)
  unfold S
  rw [W.pathOp_massAt]
  cases rev
  · exact ⟨hl,hr⟩
  · simp only [ite_true, transpose_transpose]
    exact ⟨hr,hl⟩

end Entangled.ContinuousGrid
