module

public import Entangled.MoveResolvent

/-!
# Entrywise meaning of the normalized moving resolvent

The user-specified reference measures μ and ρ here are unweighted cell
masses. They can differ from the enlarged masses used to measure motion.
-/

@[expose] public noncomputable section
namespace Entangled.Motion.Weights
open Spectral Spectral.MoveDual Matrix Real Filter Topology

variable {V D K : Type} [Fintype D] [Fintype K] [DecidableEq D] [DecidableEq K]
    {ν : V → D → ℝ} {τ : ℝ} (W : Weights V D ν τ)

/-- The distinguished kernel multiplied by the square roots of its
two current measures. P and Q allow independent measure insertions. -/
def normEdge (i j : V) (μ ρ : D → ℝ) (U : D → D → ℝ) (t : ℝ) (P Q : D → ℝ) :=
  Atom.matrixOf (fun x => μ x * W.γ t i x * P x) (fun y => ρ y * W.γ t j y * Q y)
    (fun x y => U x y * (W.M t / (W.w t i x * W.w t j y)))

/-- C includes the auxiliary column mass factors at the base point.
Only its row densities contain a distinguished weight. -/
def normBlock (i : V) (μ : D → ℝ) (C : Matrix D K ℝ) (t : ℝ) (P : D → ℝ) (H : K → ℝ) :=
  Matrix.of fun x k => √(μ x * W.γ t i x * P x) * C x k * √(H k)

end Entangled.Motion.Weights
