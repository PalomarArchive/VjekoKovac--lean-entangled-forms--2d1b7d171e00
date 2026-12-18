module

public import Entangled.MoveResolventDual

/-!
# Resolvent of a reweighted edge in fixed cell coordinates

The normal matrix is diag(b) − λ Sᵀ diag(a) S, where the factors
a and b are respectively the reciprocal row weight ratio and the
column weight ratio. Measure changes multiply a and divide b and
also affect the two ordinary products in the pairing.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.MoveDual
open Matrix
open scoped Matrix.Norms.Operator

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ)

def normal (a : I → ℝ) (b : J → ℝ) :=
  diagonal b - l • (Sᵀ * (diagonal a * S))

def insertion (a : I → ℝ) (b : J → ℝ) :=
  diagonal b + l • (Sᵀ * (diagonal a * S))

def value (a : I → ℝ) (b : J → ℝ) :=
  hsDot ((normal l S a b)⁻¹ * (Sᵀ * C)) (Sᵀ * C)

/-- The normalized measure variation for the three groups. -/
def measureValue (a : I → ℝ) (b : J → ℝ) (z : I → ℝ) (v : J → ℝ)
    (d : K → ℝ) (u : ℝ) :=
  quad (normal l S (fun i => a i * (1 + u * z i)) (fun j => b j / (1 + u * v j)))
    (Sᵀ * (diagonal (fun i => 1 + u * z i) * C)) (diagonal (fun k => 1 + u * d k))

def first (a : I → ℝ) (b : J → ℝ) (z : I → ℝ) (v : J → ℝ) (d : K → ℝ) :=
  response (normal l S a b) (Sᵀ * C) (Sᵀ * (diagonal z * C))
    (insertion l S (a*z) (b*v)) (diagonal d)

theorem measure_zero (a : I → ℝ) (b : J → ℝ) (z : I → ℝ) (v : J → ℝ) (d : K → ℝ) :
    measureValue l S C a b z v d 0 = value l S C a b := by
  simp [measureValue, quad, value, ← Pi.one_def]

omit [Fintype J] in
theorem normal_symm (a : I → ℝ) (b : J → ℝ) :
    (normal l S a b)ᵀ = normal l S a b := by
  simp only [normal, transpose_sub, diagonal_transpose, transpose_smul,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]

omit [Fintype J] in
theorem insertion_symm (a : I → ℝ) (b : J → ℝ) :
    (insertion l S a b)ᵀ = insertion l S a b := by
  simp only [insertion, transpose_add, diagonal_transpose, transpose_smul,
    transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem unit_normal (ht : small l Sᵀ) : IsUnit (normal l S 1 1) := by
  have he : normal l S 1 1 * res l Sᵀ = 1 := by
    simpa [normal] using res_left ht
  exact ⟨Units.mkOfMulEqOne _ _ he, rfl⟩

theorem inv_normal (ht : small l Sᵀ) : (normal l S 1 1)⁻¹ = res l Sᵀ := by
  apply Matrix.inv_eq_right_inv
  simpa [normal] using res_left ht

omit [Fintype K] [DecidableEq K] in
theorem opt (h : small l S) (ht : small l Sᵀ) :
    (normal l S 1 1)⁻¹ * (Sᵀ * C) = optimizer l S C := by
  have he : normal l S 1 1 * optimizer l S C = Sᵀ * C := by
    simpa [normal, action, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
      using optimizer_action h C
  have hh : (normal l S 1 1)⁻¹ * normal l S 1 1 = 1 := by
    rw [inv_normal _ _ ht]
    simpa [normal] using res_right ht
  rw [← he, ← Matrix.mul_assoc, hh, Matrix.one_mul]

omit [DecidableEq K] in
theorem value_base (h : small l S) (ht : small l Sᵀ) :
    value l S C 1 1 = rarePotential l S C := by
  rw [value, opt l S C h ht, rare_eq]

omit [Fintype K] [DecidableEq K] in
theorem adjoint (z : I → ℝ) (v : J → ℝ) (ht : small l Sᵀ) :
    (normal l S 1 1)⁻¹ * (Sᵀ * (diagonal z * C) +
      insertion l S z v * optimizer l S C) = moveDual l S C z v := by
  rw [inv_normal l S ht]
  simp only [moveDual, insertion, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, add_comm, add_left_comm]

theorem d_normal {a : ℝ → I → ℝ} {b : ℝ → J → ℝ} {α : I → ℝ} {β : J → ℝ}
    (ha : ∀ i, HasDerivAt (fun t => a t i) (α i) 0)
    (hb : ∀ j, HasDerivAt (fun t => b t j) (β j) 0) :
    HasDerivAt (fun t => normal l S (a t) (b t)) (normal l S α β) 0 :=
  (diag hb).sub ((left Sᵀ (right S (diag ha))).const_smul l)

theorem d_insertion {a : ℝ → I → ℝ} {b : ℝ → J → ℝ} {α : I → ℝ} {β : J → ℝ}
    (ha : ∀ i, HasDerivAt (fun t => a t i) (α i) 0)
    (hb : ∀ j, HasDerivAt (fun t => b t j) (β j) 0) :
    HasDerivAt (fun t => insertion l S (a t) (b t)) (insertion l S α β) 0 :=
  (diag hb).add ((left Sᵀ (right S (diag ha))).const_smul l)

private theorem affine (u : ℝ) : HasDerivAt (fun t : ℝ => 1 + t * u) u 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add 1

/-- The first variation really is a derivative in the measure parameter. -/
theorem first_spec (a : I → ℝ) (b : J → ℝ) (z : I → ℝ) (v : J → ℝ) (d : K → ℝ)
    (hu : IsUnit (normal l S a b)) :
    HasDerivAt (measureValue l S C a b z v d) (first l S C a b z v d) 0 := by
  let aa := fun (t : ℝ) i => a i * (1 + t * z i)
  let bb := fun (t : ℝ) j => b j / (1 + t * v j)
  let B := fun (t : ℝ) => Sᵀ * (diagonal (fun i => 1 + t * z i) * C)
  let H := fun (t : ℝ) => diagonal (fun k => 1 + t * d k)
  have ha (i : I) : HasDerivAt (fun t => aa t i) ((a*z) i) 0 :=
    (affine _).const_mul _
  have hb (j : J) : HasDerivAt (fun t => bb t j) ((-(b*v)) j) 0 := by
    simpa [bb, Pi.div_def] using ((hasDerivAt_const (0:ℝ) (b j)).div (affine (v j)) (by simp))
  have hN := d_normal l S ha hb
  rw [show normal l S (a*z) (-(b*v)) = -(insertion l S (a*z) (b*v)) by
    rw [normal,insertion,Pi.neg_def,← diagonal_neg]; abel] at hN
  have hB : HasDerivAt B (Sᵀ * (diagonal z * C)) 0 :=
    left Sᵀ (right C (diag (f := fun t i => 1 + t * z i) fun i => affine _))
  have hH : HasDerivAt H (diagonal d) 0 :=
    diag (f := fun t k => 1 + t * d k) (fun k => affine _)
  have hu' : IsUnit (normal l S (aa 0) (bb 0)) := by simpa [aa,bb] using hu
  have hh := quad_deriv hN hB hH hu' (normal_symm _ _ _ _) (by simp [H, ← Pi.one_def])
  simp only [aa, bb, H, B, zero_mul, add_zero, div_one, mul_one,
    diagonal_one, Matrix.one_mul] at hh
  exact hh

end Entangled.Spectral.MoveDual
