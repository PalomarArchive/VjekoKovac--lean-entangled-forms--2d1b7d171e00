module

public import Entangled.GraphCompletion
public import Entangled.GraphConclusion

/-!
# Theorem 2 of Vjekoslav Kovač, Entangled singular integral forms
associated with undirected graphs

The uniform real Gaussian estimate is proved by the graph argument.
The general-kernel expansion and finite-grid limit give the complex
inequality, which extends to jointly Lebesgue measurable evaluation.
-/

@[expose] public noncomputable section
namespace Entangled
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem continuous_graph_bound (G : Graph V E) (L : Forms V) (p : E → ℝ) :
    TheoremTwoAE G L p := by
  apply theoremTwoAE_of_theoremTwo
  exact ContinuousGrid.theoremTwo_of_real_windows G L p
    (fun ht _ => ContinuousGrid.gaussian_bound G L ht)

end Entangled
