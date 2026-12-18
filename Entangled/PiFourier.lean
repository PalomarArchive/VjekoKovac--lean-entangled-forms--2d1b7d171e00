module

public import Mathlib.Analysis.Fourier.Convolution

/-!
# Fourier transform in product coordinates

The manuscript uses the usual dot product on the space of vertex tuples.
Transport the product coordinates to Euclidean space only for the Fourier
transform. The change of norm preserves product Lebesgue measure.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer
open scoped FourierTransform

variable {V : Type} [Fintype V]

/-- Fourier transform with phase $-2πi x·ξ$, in the original coordinates. -/
def piFourier (f : (V → ℝ) → ℂ) (ξ : V → ℝ) : ℂ :=
  𝓕 (fun x : EuclideanSpace ℝ V => f (WithLp.ofLp x)) (WithLp.toLp 2 ξ)

end Entangled.Transfer
