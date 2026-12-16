module

public import Entangled.AtomTriangle
public import Entangled.AtomWeights
public import Entangled.LargeBand

/-!
# Matrix coordinates for the graph triangle

The weight of a vertex is split equally between its two adjacent matrices.
This gives the unweighted Euclidean pairing used in the mode estimates.
The identity remains valid with zero vertex weights.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle

open Finset Matrix

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
variable (G : Graph V E) (μ : V → D → ℝ) (σ : V → D → ℝ) (F : E → D × D → ℝ)

def mat (r s : V) : Matrix D D ℝ :=
  matrixOf (μ r) (μ s) (link G F r s)

def diagV [DecidableEq D] (r s t : V) (x : V → D) : Matrix D D ℝ :=
  diagonal (multiplier G σ F r s t x)

variable [DecidableEq D]

private theorem split_weights {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (u v w f j z : ℝ) :
    p * u * (q * v) * (r * w) * f * j * z =
      (Real.sqrt q * f * Real.sqrt p * u * (Real.sqrt p * z * Real.sqrt r)) *
      (v * (Real.sqrt q * j * Real.sqrt r) * w) := by
  ring_nf
  rw [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hr]
  ring

omit [Fintype V] in
theorem contraction_matrix (hμ : ∀ i a, 0 ≤ μ i a) (r s t : V) (x : V → D) :
    contraction G μ σ F r s t x =
      Modes.form (mat G μ F s r) (mat G μ F s t) (mat G μ F r t)
        (diagV G σ F r s t x) (diagV G σ F s r t x) (diagV G σ F t r s x) := by
  unfold contraction Modes.form Modes.pair
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [diagV, Matrix.mul_diagonal, Matrix.diagonal_mul, mat,
    matrixOf, Matrix.of_apply]
  exact split_weights (hμ r a) (hμ s b) (hμ t c) _ _ _ _ _ _

omit [DecidableEq D] in
/-- The pairing can also be expressed as a trace. -/
theorem form_trace (A B C X Y Z : Matrix D D ℝ) :
    Modes.form A B C X Y Z = Matrix.trace (A * X * C * (Y * B * Z)ᵀ) := by
  unfold Modes.form Modes.pair Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

theorem factor_matrix [Nonempty D] (hμ : ∀ i a, 0 ≤ μ i a)
    {r s t : V} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    (∑ x : V → D, (∏ i, μ i (x i) * σ i (x i)) *
      ∏ e, F e (x (G.left e), x (G.right e))) =
    (Fintype.card D : ℝ)⁻¹ ^ 3 *
      ∑ x, rest G μ σ F r s t x *
        Modes.form (mat G μ F s r) (mat G μ F s t) (mat G μ F r t)
          (diagV G σ F r s t x) (diagV G σ F s r t x) (diagV G σ F t r s x) := by
  simp_rw [← contraction_matrix G μ σ F hμ]
  exact factor_field G μ σ F hrs hrt hst

theorem factor_matrix_complex [Nonempty D] (hμ : ∀ i a, 0 ≤ μ i a)
    {r s t : V} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    total G μ (fun i a => (σ i a : ℂ)) (fun e a => (F e a : ℂ)) =
    ((Fintype.card D : ℝ)⁻¹ ^ 3 *
      ∑ x, rest G μ σ F r s t x *
        Modes.form (mat G μ F s r) (mat G μ F s t) (mat G μ F r t)
          (diagV G σ F r s t x) (diagV G σ F s r t x) (diagV G σ F t r s x) : ℝ) := by
  rw [← factor_matrix G μ σ F hμ hrs hrt hst]
  unfold total
  push_cast
  rfl

end Entangled.Atom.Triangle
