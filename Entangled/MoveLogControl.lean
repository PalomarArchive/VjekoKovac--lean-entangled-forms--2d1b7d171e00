module

public import Entangled.MixedLog

/-!
# Entrywise hypotheses for the logarithmic estimates of §4.3

The functions r and s are the square roots of the two masses. The
column set may include a block label and several coordinates. The
logarithmic derivative envelopes u and v may include a constant
contribution from the scale normalizer. The direction z is carried
by the columns. Apply the same construction to the transpose to put
the direction on the row.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral

variable {I J : Type*} [Fintype I] [Fintype J]

/-- B bounds the masses and second moment, e pays for the variation.
The last inequality accounts for the direction and the logarithmic
derivative falling on a common column variable. -/
structure LogControl (F N : Matrix I J ℝ) (r : I → ℝ) (s : J → ℝ)
    (u : I → ℝ) (v z : J → ℝ) (B e : ℝ) : Prop where
  hr : ∀ i, 0 ≤ r i
  hs : ∀ j, 0 ≤ s j
  hu : ∀ i, 0 ≤ u i
  hv : ∀ j, 0 ≤ v j
  hB : 0 ≤ B
  he : 0 ≤ e
  base : ∀ i j, |F i j| ≤ r i * s j
  dot : ∀ i j, |N i j| ≤ (u i + v j) * (r i * s j)
  rows : ∑ i, r i ^ 2 ≤ B
  cols : ∑ j, s j ^ 2 ≤ B
  moment : ∑ j, s j ^ 2 * z j ^ 2 ≤ B
  rowCost : ∑ i, u i * r i ^ 2 ≤ e
  colCost : ∑ j, v j * s j ^ 2 ≤ e
  joint : ∑ j, v j * s j ^ 2 * |z j| ≤ e

end Entangled.Spectral
