module

public import Entangled.Boxes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Definitions for the continuous graph bound

The joint Borel version is extended to completed product measures in GraphCompletion.
-/
noncomputable section
namespace Entangled
open MeasureTheory Set SchwartzMap
open scoped ENNReal
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

section Continuous

abbrev Forms (V : Type) := V → Plane →ₗ[ℝ] ℝ
abbrev Family (V : Type) [Fintype V] := Plane → ℝ → 𝓢(V → ℝ, ℂ)

def edgeMap (G : Graph V E) (L : Forms V) (e : E) : Plane →ₗ[ℝ] Plane :=
  (L (G.left e)).prod (L (G.right e))

def Transverse (G : Graph V E) (L : Forms V) : Prop :=
  ∀ e, LinearMap.det (edgeMap G L e) ≠ 0

def center (L : Forms V) (z : Plane) : V → ℝ := fun i => L i z

/-- All other coordinates are fixed in the cancellation integral. -/
structure Admissible (P : Set V) (φ : Family V) : Prop where
  joint : Measurable (fun u : Plane × (Ioi (0 : ℝ)) × (V → ℝ) => φ u.1 u.2.1.val u.2.2)
  bounded : ∀ k n : ℕ, ∃ B : ℝ, ∀ z T, 0 < T → SchwartzMap.seminorm ℝ k n (φ z T) ≤ B
  cancel : ∀ z T, 0 < T → ∀ i ∈ P, ∀ v : V → ℝ,
    (∫ s : ℝ, φ z T (Function.update v i s)) = 0

def Controlled (φ : Family V) (d : ℕ) (B : ℝ) : Prop :=
  ∀ k ≤ d, ∀ n ≤ d, ∀ z T, 0 < T → SchwartzMap.seminorm ℝ k n (φ z T) ≤ B

/-- Local integrand in the vertex coordinates. -/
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

/-- Continuous estimate for jointly measurable kernels. A single finite order d works before any family is given. -/
def TheoremTwo (G : Graph V E) (L : Forms V) (p : E → ℝ) : Prop :=
  Transverse G L → Holder p → ∃ d : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : Set V, Selected G P →
    ∀ φ : Family V, Admissible P φ → Controlled φ d B →
    ∀ F : E → Plane → ℂ, Inputs p F volume →
      continuousCost G L φ F (Ioi 0) ≤ ENNReal.ofReal C * normProduct p F volume

end Continuous
end Entangled
