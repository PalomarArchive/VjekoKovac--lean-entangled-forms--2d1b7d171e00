module

public import Entangled.MixedRareSchur

/-!
# Schur estimates for changing weights in §4.3

The dual optimizer W and its first measure variation sum the two families
of alternating paths appearing in the proof. Removing the direct insertion
on the dual endpoint leaves a uniformly bounded kernel. These estimates
use no entrywise upper bound on the distinguished kernel.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J]

/-- Insert the measure directions on the row and distinguished column.
The direct contribution of the distinguished column is retained. -/
def moveDual (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ)
    (z : I → ℝ) (v : J → ℝ) :=
  let W := optimizer l S C
  res l Sᵀ * (Sᵀ * (diagonal z * (C + l • (S * W))) + diagonal v * W)

/-- Entrywise bounds in the normalized cell basis. The three vectors
are square roots of the row, distinguished and auxiliary column masses. -/
structure MovePath (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ)
    (z : I → ℝ) (v : J → ℝ) (r : I → ℝ) (s : J → ℝ) (t : K → ℝ) (B : ℝ) : Prop where
  W : ∀ j k, |optimizer l S C j k| ≤ B * (s j * t k)
  SW : ∀ i k, |(S * optimizer l S C) i k| ≤ B * (r i * t k)
  dW : ∀ j k, |(moveDual l S C z v - diagonal v * optimizer l S C) j k| ≤ B * (s j * t k)
  SdW : ∀ i k, |(S * moveDual l S C z v) i k| ≤ B * (r i * t k)

end Entangled.Spectral
