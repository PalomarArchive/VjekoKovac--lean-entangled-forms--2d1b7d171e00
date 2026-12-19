module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Theorem 2 of Entangled singular integral forms associated with undirected graphs

An independent Mathlib-only specification. The family has jointly
Lebesgue measurable evaluation on the positive scales. Cancellations
and uniform Schwartz estimates are required at every parameter pair.
-/

@[expose] public noncomputable section
namespace Entangled
open MeasureTheory Set SchwartzMap
open scoped ENNReal

abbrev Plane := ℝ × ℝ

/-- Edges are indexed, and their endpoints are ordered for evaluating inputs.
The injectivity condition is on the *unordered* pairs. -/
structure Graph (V E : Type) [Fintype E] where
  left : E → V
  right : E → V
  distinct : ∀ e, left e ≠ right e
  simple : Function.Injective (fun e => ({left e, right e} : Set V))
  incident : ∀ i, ∃ e, i = left e ∨ i = right e
  many : 2 ≤ Fintype.card E

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def Selected (G : Graph V E) (P : Set V) : Prop :=
  ∀ e, ¬ P ⊆ {G.left e, G.right e}

structure Holder (p : E → ℝ) : Prop where
  interior : ∀ e, 1 < p e
  total : ∑ e, 1 / p e = 1

def Inputs (p : E → ℝ) (F : E → Plane → ℂ) (μ : Measure Plane) : Prop :=
  ∀ e, MemLp (F e) (ENNReal.ofReal (p e)) μ

def normProduct (p : E → ℝ) (F : E → Plane → ℂ) (μ : Measure Plane) : ℝ≥0∞ :=
  ∏ e, eLpNorm (F e) (ENNReal.ofReal (p e)) μ

def edge (G : Graph V E) (e : E) (x : V → ℝ) : Plane := (x (G.left e), x (G.right e))

def graphProduct (G : Graph V E) (F : E → Plane → ℂ) (x : V → ℝ) : ℂ :=
  ∏ e, F e (edge G e x)

open Classical
/-- A guard against the Bochner integral's default value off its domain. -/
def absIntegral {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) : ℝ≥0∞ :=
  if Integrable f μ then ‖∫ x, f x ∂μ‖ₑ else ∞

abbrev Forms (V : Type) := V → Plane →ₗ[ℝ] ℝ
abbrev Family (V : Type) [Fintype V] := Plane → ℝ → 𝓢(V → ℝ, ℂ)

def edgeMap (G : Graph V E) (L : Forms V) (e : E) : Plane →ₗ[ℝ] Plane :=
  (L (G.left e)).prod (L (G.right e))

def Transverse (G : Graph V E) (L : Forms V) : Prop :=
  ∀ e, LinearMap.det (edgeMap G L e) ≠ 0

def center (L : Forms V) (z : Plane) : V → ℝ := fun i => L i z

/-- All other coordinates are fixed in the cancellation integral. -/
structure AdmissibleAE (P : Set V) (φ : Family V) : Prop where
  joint : AEMeasurable (fun u : (ℝ × Plane) × (V → ℝ) => φ u.1.2 u.1.1 u.2)
    (((volume.restrict (Ioi (0 : ℝ))).prod volume).prod volume)
  bounded : ∀ k n : ℕ, ∃ B : ℝ, ∀ z T, 0 < T → SchwartzMap.seminorm ℝ k n (φ z T) ≤ B
  cancel : ∀ z T, 0 < T → ∀ i ∈ P, ∀ v : V → ℝ,
    (∫ s : ℝ, φ z T (Function.update v i s)) = 0

def Controlled (φ : Family V) (d : ℕ) (B : ℝ) : Prop :=
  ∀ k ≤ d, ∀ n ≤ d, ∀ z T, 0 < T → SchwartzMap.seminorm ℝ k n (φ z T) ≤ B

/-- Direct x-variable formula of the paper. -/
def localForm (G : Graph V E) (L : Forms V) (φ : Family V) (F : E → Plane → ℂ)
    (z : Plane) (T : ℝ) (x : V → ℝ) : ℂ :=
  ((T ^ Fintype.card V)⁻¹ : ℝ) •
    (graphProduct G F x * φ z T (T⁻¹ • (x - center L z)))

def scaleCost (G : Graph V E) (L : Forms V) (φ : Family V) (F : E → Plane → ℂ)
    (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Plane, absIntegral volume (localForm G L φ F z T)

def continuousCost (G : Graph V E) (L : Forms V) (φ : Family V) (F : E → Plane → ℂ)
    (s : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ T in s, scaleCost G L φ F T * ENNReal.ofReal T⁻¹

def TheoremTwoAE (G : Graph V E) (L : Forms V) (p : E → ℝ) : Prop :=
  Transverse G L → Holder p → ∃ d : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : Set V, Selected G P →
    ∀ φ : Family V, AdmissibleAE P φ → Controlled φ d B →
    ∀ F : E → Plane → ℂ, Inputs p F volume →
      continuousCost G L φ F (Ioi 0) ≤ ENNReal.ofReal C * normProduct p F volume

theorem continuous_graph_bound (G : Graph V E) (L : Forms V) (p : E → ℝ) :
    TheoremTwoAE G L p := by
  sorry

end Entangled
