module

public import Entangled.GridCases
public import Entangled.GridBounds
public import Entangled.AtomTriangleMatrix

/-!
# Real matrix form of the triangle test

This is the interface between the q-adic boxes and the spectral calculation
of Section 3. Signs and changed inputs are real by construction of a test.
Normalized cell indicators account for the two square roots of the atom
mass, including at the endpoints of the distinguished edge.
-/

@[expose] public noncomputable section
namespace Entangled.Grid
open Atom.Triangle Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E} {q : ℕ}

namespace Data
variable (D : Data G q)

def weights (p : Path V q) := μ G D.e D.U D.τ p
def signsR (p : Path V q) (i : V) (x : D.Label) := (D.σ p i x.1).re
def inputsR (p : Path V q) (e : E) (x : D.Label × D.Label) :=
  (changed G D.e D.U D.τ p e x).re

theorem signsR_eq (p : Path V q) (i : V) (x : D.Label) :
    (D.signsR p i x : ℂ) = D.σ p i x.1 := by
  apply Complex.ext
  · rfl
  · exact (D.real_signs p i x.1).symm

theorem inputsR_eq (p : Path V q) (e : E) (x : D.Label × D.Label) :
    (D.inputsR p e x : ℂ) = changed G D.e D.U D.τ p e x := by
  apply Complex.ext
  · rfl
  · exact (D.Z_real p e x.1 x.2).symm

def matrixCost (r s t : V) (p : Path V q) : ℝ :=
  let η := D.weights p
  let d := D.signsR p
  let F := D.inputsR p
  normalizer G D.e D.U D.τ p * ((Fintype.card D.Label : ℝ)⁻¹ ^ 3 *
    ∑ x, |rest G η d F r s t x| *
      |Modes.form (mat G η F s r) (mat G η F s t) (mat G η F r t)
        (diagV G d F r s t x) (diagV G d F s r t x) (diagV G d F t r s x)|)

private theorem rest_eq (r s t : V) (p : Path V q) (x : V → D.Label) :
    ((rest G (D.weights p) (D.signsR p) (D.inputsR p) r s t x : ℝ) : ℂ) =
    rest G (D.weights p) (fun i a => D.σ p i a.1) (changed G D.e D.U D.τ p) r s t x := by
  simp [rest, away, edgeVal, apply_ite Complex.ofReal, D.signsR_eq, D.inputsR_eq]

private theorem contraction_eq (r s t : V) (p : Path V q) (x : V → D.Label) :
    ((contraction G (D.weights p) (D.signsR p) (D.inputsR p) r s t x : ℝ) : ℂ) =
    contraction G (D.weights p) (fun i a => D.σ p i a.1) (changed G D.e D.U D.τ p) r s t x := by
  simp [contraction, multiplier, incident, edgeVal, link, side,
    apply_ite Complex.ofReal, D.signsR_eq, D.inputsR_eq]

theorem matrixCost_eq (r s t : V) (p : Path V q) :
    D.matrixCost r s t p = D.triLocal r s t p := by
  have hn : ∀ i x, 0 ≤ D.weights p i x := μ_nonneg G D.e D.U D.τ_pos p
  unfold matrixCost triLocal
  dsimp only
  simp_rw [← contraction_matrix G (D.weights p) (D.signsR p) (D.inputsR p) hn]
  congr 2
  apply sum_congr rfl
  intro x _
  rw [← show D.weights p = μ G D.e D.U D.τ p from rfl,
    ← D.rest_eq r s t p x, ← D.contraction_eq r s t p x, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

end Data

def MatrixTests (G : Graph V E) (q : ℕ) (A C : ℝ) : Prop :=
  ∀ D : Data G q, ∀ r ∈ D.P, ∀ s ∈ D.P, ∀ t ∈ D.P,
    r ≠ s → r ≠ t → s ≠ t → Joined G r s → Joined G r t → Joined G s t →
    sumCost D.w D.N (D.matrixCost r s t) ≤ D.target A C

theorem theoremOne_of_rows_and_matrices (G : Graph V E) (q : ℕ) (p : E → ℝ)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hR : Rows G q A C) (hM : MatrixTests G q A C) :
    TheoremOne G q p := by
  apply theoremOne_of_cases G q p hA hC hR
  intro D r hr s hs t ht hrs hrt hst h₁ h₂ h₃
  have he : D.triLocal r s t = D.matrixCost r s t := (funext (D.matrixCost_eq r s t)).symm
  rw [Data.tri, he]
  exact hM D r hr s hs t ht hrs hrt hst h₁ h₂ h₃

end Entangled.Grid
