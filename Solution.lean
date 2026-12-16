module

public import Entangled.TwoEdges
public import Entangled.Continuous
public import Entangled.DyadicReduction
public import Entangled.ContinuousReduction
public import Entangled.AllScales
public import Entangled.TwoAll
public import Entangled.Star
public import Entangled.ScalarMany
public import Entangled.ContinuousTwo
public import Entangled.Grid
public import Entangled.ContinuousGrid

@[expose] public section

/-! Proofs of the statements in the independent Comparator specification. -/
noncomputable section
namespace Entangled
open MeasureTheory Set SchwartzMap
open scoped ENNReal
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

/-- All generations of the dyadic estimate, two edges, both exponents 2. -/
theorem dyadic_two_edges (G : Graph V E) (hcard : Fintype.card E = 2)
    (hq : 2 ≤ q) (P : Set V) (hP : Selected G P)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : ∀ i, MemLp (F i) 2 square) :
    dyadic G w σ F ≤ ∏ i, eLpNorm (F i) 2 square :=
  two_edge_bound G hcard hq P hP w hw σ hs F hF

/-- All graphs, first N generations. No cancellation needed for this loss. -/
theorem dyadic_depth (G : Graph V E) (hq : 2 ≤ q) (p : E → ℝ) (hp : Holder p)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (P : Set V) (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : Inputs p F square) (N : ℕ) :
    ∑ n ∈ Finset.range N, average w (boxCost G σ F) n [] ≤ N * normProduct p F square :=
  dyadic_truncation G hq p hp w hw P σ hs F hF N

omit [DecidableEq V] in
/-- All graphs, arbitrary positive interval of scales and general kernels.
The explicit factor is finite. The estimate incurs a logarithmic loss. -/
theorem continuous_window (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (p : E → ℝ) (hp : Holder p) (F : E → Plane → ℂ) (hF : Inputs p F volume)
    (φ : Family V) (B : ℝ) (hc : Controlled φ (Fintype.card V + 1) B)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    factor G L p B < ∞ ∧ continuousCost G L φ F (Ioc a b) ≤
      factor G L p B * normProduct p F volume * ENNReal.ofReal (Real.log (b / a)) :=
  ⟨factor_finite G L p hp B, continuous_truncation G L ht p hp F hF φ B hc a b ha hab⟩

/-- All positive scales for two disjoint edges seeing the same center.
Each fixed factor has zero integral over the plane. -/
theorem continuous_two_edges (ψ χ : 𝓢(Plane, ℂ))
    (hψ : (∫ x, ψ x) = 0) (hχ : (∫ x, χ x) = 0) :
    (∃ K : 𝓢((Bool × Bool) → ℝ, ℂ), PairKernel (fun _ _ => K) ψ χ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Family (Bool × Bool), PairKernel φ ψ χ →
    ∀ f g : Plane → ℂ, MemLp f 2 volume → MemLp g 2 volume →
      continuousCost pairGraph pairForms φ (pairData f g) (Ioi 0) ≤
        ENNReal.ofReal C * (eLpNorm f 2 volume * eLpNorm g 2 volume) :=
  pair_all_scales ψ χ hψ hχ

/-- Conditional reduction, with a uniform simple-function hypothesis. -/
theorem dyadic_from_restricted [Nonempty E] (G : Graph V E) (q : ℕ) (p : E → ℝ)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 < C) (h : RestrictedDyadic G q A C) :
    TheoremOne G q p :=
  dyadic_reduction G q p A C hA hC h

/-- Conditional reduction, including all positive scales and the finite
seminorm order. The displayed uniform estimate remains a hypothesis. -/
theorem continuous_from_restricted [Nonempty E] (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : Transverse G L → Holder p → ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, 0 ≤ A ∧
      ∀ P : Set V, Selected G P →
      ∀ φ : Family V, Admissible P φ → Controlled φ d B →
        ContinuousReduction.Restricted G L φ A C) :
    TheoremTwo G L p :=
  ContinuousReduction.theoremTwo_of_restricted G L p h

/-- Theorem 1 on every two-edge graph, for every admissible exponent pair. -/
theorem dyadic_two_exponents (G : Graph V E) (hcard : Fintype.card E = 2)
    (q : ℕ) (p : E → ℝ) : TheoremOne G q p :=
  dyadic_two_all G hcard q p

/-- Theorem 1 on arbitrary finite matchings. -/
theorem dyadic_all_matchings (G : Graph V E)
    (hd : ∀ i j, i ≠ j →
      Disjoint ({G.left i, G.right i} : Set V) {G.left j, G.right j})
    (q : ℕ) (p : E → ℝ) : TheoremOne G q p :=
  dyadic_matching_all G hd q p

/-- Theorem 2 at (2,2) on every two-edge graph, with general kernels. -/
theorem continuous_two_general (G : Graph V E) (L : Forms V)
    (hcard : Fintype.card E = 2) : TheoremTwo G L (fun _ => 2) :=
  continuous_pair_general G L hcard

/-- Theorem 1 on arbitrary finite stars, in either endpoint order. -/
theorem dyadic_all_stars (G : Graph V E) (i : V)
    (hi : ∀ e, i ∈ ({G.left e, G.right e} : Set V))
    (q : ℕ) (p : E → ℝ) : TheoremOne G q p :=
  star_theorem G i hi q p

/-- Finite tables suffice for (1.4). Both the mesh and the truncation
are arbitrary, and the restricted estimate is the hypothesis. -/
theorem dyadic_from_grids [Nonempty E] (G : Graph V E) (q : ℕ) (p : E → ℝ)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 < C) (h : Grid.Restricted G q A C) :
    TheoremOne G q p :=
  Grid.reduction G q p A C hA hC h

/-- Finite tables on expanding squares suffice for (1.7), assuming a
uniform restricted estimate for the original continuous kernels. -/
theorem continuous_from_grids [Nonempty E] (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : Transverse G L → Holder p → ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, 0 ≤ A ∧
      ∀ P : Set V, Selected G P →
      ∀ φ : Family V, Admissible P φ → Controlled φ d B → ContinuousGrid.Tests G L φ A C) :
    TheoremTwo G L p :=
  ContinuousGrid.theoremTwo_of_grids G L p h

end Entangled
