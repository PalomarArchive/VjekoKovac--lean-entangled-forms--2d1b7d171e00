module

public import Entangled.GeneralKernels

/-!
# Theorem 2 of Vjekoslav Kovač, Entangled singular integral forms
associated with undirected graphs

This is a conditional reduction. The unproved hypothesis is the
uniform shifted Gaussian estimate for real, bounded finite tables.
-/

@[expose] public noncomputable section
namespace Entangled
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem continuous_from_gaussian (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : Transverse G L → Holder p → ContinuousGrid.GaussianBound G L) :
    TheoremTwo G L p := by
  exact ContinuousGrid.theoremTwo_of_real_windows G L p h

end Entangled
