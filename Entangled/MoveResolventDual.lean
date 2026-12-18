module

public import Entangled.MoveResolventCalc

/-!
# An exact two-parameter calculation for the distinguished functional

The row and distinguished-column directions enter the symmetric normal
matrix. Auxiliary columns enter the final pairing by a diagonal factor.
The mixed derivative uses only a single additional linear solve.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.MoveDual
open Matrix
open scoped Matrix.Norms.Operator

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]

/-- At fixed weights H contains the auxiliary column densities. -/
def quad (A : Matrix J J ℝ) (B : Matrix J K ℝ) (H : Matrix K K ℝ) :=
  hsDot (A⁻¹ * B) (B * H)

/-- First measure variation when B has velocity D, A has velocity −R
and the auxiliary column diagonal has velocity T. -/
def response (A : Matrix J J ℝ) (B D : Matrix J K ℝ)
    (R : Matrix J J ℝ) (T : Matrix K K ℝ) :=
  let W := A⁻¹ * B
  2 * hsDot W D + hsDot W (R * W) + hsDot W (B * T)

theorem solve_deriv {A : ℝ → Matrix J J ℝ} {D : Matrix J J ℝ}
    {B : ℝ → Matrix J K ℝ} {F : Matrix J K ℝ} {x : ℝ}
    (hA : HasDerivAt A D x) (hB : HasDerivAt B F x) (hu : IsUnit (A x)) :
    HasDerivAt (fun t => (A t)⁻¹ * B t)
      ((A x)⁻¹ * (F - D * ((A x)⁻¹ * B x))) x := by
  have hh := product (inverse hA hu) hB
  rwa [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, neg_add_eq_sub,
    ← Matrix.mul_sub] at hh

theorem solve_fixed {A : ℝ → Matrix J J ℝ} {D : Matrix J J ℝ}
    {x : ℝ} (hA : HasDerivAt A D x) (hu : IsUnit (A x)) (B : Matrix J K ℝ) :
    HasDerivAt (fun t => (A t)⁻¹ * B)
      (-((A x)⁻¹ * (D * ((A x)⁻¹ * B)))) x := by
  simpa only [zero_sub, Matrix.mul_neg] using
    solve_deriv hA (hasDerivAt_const x B) hu

variable [DecidableEq K]

theorem quad_deriv {A : ℝ → Matrix J J ℝ} {R : Matrix J J ℝ}
    {B : ℝ → Matrix J K ℝ} {D : Matrix J K ℝ}
    {H : ℝ → Matrix K K ℝ} {T : Matrix K K ℝ} {x : ℝ}
    (hA : HasDerivAt A (-R) x) (hB : HasDerivAt B D x) (hH : HasDerivAt H T x)
    (hu : IsUnit (A x)) (hs : (A x)ᵀ = A x) (ho : H x = 1) :
    HasDerivAt (fun t => quad (A t) (B t) (H t))
      (response (A x) (B x) D R T) x := by
  have hd := dot (solve_deriv hA hB hu) (product hB hH)
  rw [ho, Matrix.mul_one, Matrix.mul_one, Matrix.neg_mul, sub_neg_eq_add,
    hsDot_left, transpose_nonsing_inv, hs, hsDot_comm, hsDot_add', hsDot_add'] at hd
  unfold quad response
  dsimp only
  convert hd using 1
  ring

omit [DecidableEq J] [DecidableEq K] in
theorem dot_fixed {W : ℝ → Matrix J K ℝ} {X : Matrix J K ℝ} {x : ℝ}
    (h : HasDerivAt W X x) (B : Matrix J K ℝ) :
    HasDerivAt (fun t => hsDot (W t) B) (hsDot X B) x := by
  have hh := dot h (hasDerivAt_const x B)
  simpa only [hsDot, Matrix.mul_zero, trace_zero, add_zero] using hh

omit [DecidableEq K] in
theorem motion_deriv {A : ℝ → Matrix J J ℝ} {D : Matrix J J ℝ}
    {x : ℝ} (hA : HasDerivAt A D x) (hu : IsUnit (A x)) (hs : (A x)ᵀ = A x)
    (B : Matrix J K ℝ) :
    HasDerivAt (fun t => hsDot ((A t)⁻¹ * B) B)
      (-hsDot ((A x)⁻¹ * B) (D * ((A x)⁻¹ * B))) x := by
  have hh := dot_fixed (solve_fixed hA hu B) B
  rw [show ∀ (X : Matrix J K ℝ), hsDot (-X) B = -hsDot X B by
    intro X; simp [hsDot], hsDot_left, transpose_nonsing_inv, hs, hsDot_comm] at hh
  exact hh

omit [DecidableEq K] in
theorem mixed_deriv {A R : ℝ → Matrix J J ℝ} {D F : Matrix J J ℝ}
    {x : ℝ} (hA : HasDerivAt A D x) (hu : IsUnit (A x)) (hs : (A x)ᵀ = A x)
    (hR : HasDerivAt R F x) (hr : (R x)ᵀ = R x)
    (B Y : Matrix J K ℝ) (T : Matrix K K ℝ) :
    let W := (A x)⁻¹ * B
    let V := (A x)⁻¹ * (Y + R x * W)
    HasDerivAt (fun t => response (A t) B Y (R t) T)
      (hsDot W (F * W) - 2 * hsDot V (D * W) - hsDot (W * T) (D * W)) x := by
  intro W V
  have hw := solve_fixed hA hu B
  let E := (A x)⁻¹ * (D * W)
  have he : HasDerivAt (fun t => (A t)⁻¹ * B) (-E) x := hw
  have hh := (((dot_fixed he Y).const_mul 2).add (dot he (product hR he))).add
    (dot_fixed he (B * T))
  have sym (Z : Matrix J K ℝ) : hsDot (-E) Z = -hsDot ((A x)⁻¹ * Z) (D * W) := by
    have hu' : hsDot (-E) Z = -hsDot E Z := by simp [hsDot]
    rw [hu', show E = (A x)⁻¹ * (D * W) from rfl, hsDot_left, transpose_nonsing_inv, hs,
      hsDot_comm]
  have sym' : hsDot W (R x * -E) = hsDot (-E) (R x * W) := by
    rw [hsDot_comm, hsDot_left, hr]
  change HasDerivAt _ (2 * hsDot (-E) Y + (hsDot (-E) (R x * W) +
    hsDot W (F * W + R x * -E)) + hsDot (-E) (B * T)) x at hh
  rw [hsDot_add', sym', sym, sym, sym, ← Matrix.mul_assoc (A x)⁻¹ B T] at hh
  change HasDerivAt (fun t => 2 * hsDot ((A t)⁻¹ * B) Y +
    hsDot ((A t)⁻¹ * B) (R t * ((A t)⁻¹ * B)) + hsDot ((A t)⁻¹ * B) (B * T)) _ x
  convert hh using 1
  unfold V
  rw [Matrix.mul_add, hsDot_add]
  ring

end Entangled.Spectral.MoveDual
