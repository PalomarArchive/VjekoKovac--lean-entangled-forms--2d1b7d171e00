module

public import Entangled.Boxes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Section 1 of Vjekoslav Kovač, Entangled singular integral forms associated with undirected graphs

The two propositions at the ends of the sections below are the research targets.
Defining either proposition makes no assertion that it has been proved.
-/
noncomputable section
namespace Entangled
open MeasureTheory Set SchwartzMap
open scoped ENNReal
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

section Dyadic
variable {q : ℕ}

/-- The values on the q subintervals are specified separately at each box. -/
structure Signs (P : Set V) (σ : Path V q → V → Fin q → ℂ) : Prop where
  bound : ∀ t i d, ‖σ t i d‖ ≤ 1
  cancel : ∀ t i, i ∈ P → ∑ d, σ t i d = 0
  outside : ∀ t i, i ∉ P → ∀ d, σ t i d = 1

def mask (σ : Path V q → V → Fin q → ℂ) (t : Path V q) (x : V → ℝ) : ℂ :=
  ∏ i, digitFn (base t i) (width t) (σ t i) (x i)

/-- The independent product average. There is no transition law here. -/
def boxCost (G : Graph V E) (σ : Path V q → V → Fin q → ℂ)
    (F : E → Plane → ℂ) (t : Path V q) : ℝ≥0∞ :=
  absIntegral (boxMeasure t) (fun x => graphProduct G F x * mask σ t x)

/-- Every branch has the product of its conditional weights. -/
def average (w : Path V q → Digit V q → ℝ) (f : Path V q → ℝ≥0∞) :
    ℕ → Path V q → ℝ≥0∞
  | 0, t => f t
  | n+1, t => ∑ d, ENNReal.ofReal (w t d) * average w f n (d :: t)

def dyadic (G : Graph V E) (w : Path V q → Digit V q → ℝ)
    (σ : Path V q → V → Fin q → ℂ) (F : E → Plane → ℂ) : ℝ≥0∞ :=
  ∑' n : ℕ, average w (boxCost G σ F) n []

/-- Theorem 1, (1.4). The constant precedes P, the laws, signs and inputs. -/
def TheoremOne (G : Graph V E) (q : ℕ) (p : E → ℝ) : Prop :=
  2 ≤ q → Holder p → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Set V), Selected G P →
    ∀ (w : Path V q → Digit V q → ℝ), Law G w →
    ∀ (σ : Path V q → V → Fin q → ℂ), Signs P σ →
    ∀ (F : E → Plane → ℂ), Inputs p F square →
      dyadic G w σ F ≤ ENNReal.ofReal C * normProduct p F square

end Dyadic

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

/-- Theorem 2, (1.7). A single finite order d works before any family is given. -/
def TheoremTwo (G : Graph V E) (L : Forms V) (p : E → ℝ) : Prop :=
  Transverse G L → Holder p → ∃ d : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : Set V, Selected G P →
    ∀ φ : Family V, Admissible P φ → Controlled φ d B →
    ∀ F : E → Plane → ℂ, Inputs p F volume →
      continuousCost G L φ F (Ioi 0) ≤ ENNReal.ofReal C * normProduct p F volume

end Continuous
end Entangled
