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
# Theorem 2, reduction to a uniform real Gaussian table bound

This independent specification imports Mathlib only. Its single
placeholder specifies an implication. The Gaussian estimate remains
a hypothesis and is spelled out below.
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

def TheoremTwo (G : Graph V E) (L : Forms V) (p : E → ℝ) : Prop :=
  Transverse G L → Holder p → ∃ d : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : Set V, Selected G P →
    ∀ φ : Family V, Admissible P φ → Controlled φ d B →
    ∀ F : E → Plane → ℂ, Inputs p F volume →
      continuousCost G L φ F (Ioi 0) ≤ ENNReal.ofReal C * normProduct p F volume


section
open Finset
variable {I : Type*} [Fintype I] [Nonempty I]
def restrictedCost (C : ℝ) (n : I → ℝ) : ℝ :=
  let m := univ.inf' univ_nonempty n
  let M := univ.sup' univ_nonempty n
  m * Real.log (4 * (M / m)) ^ C
end

namespace Heat
open Real

def g (s x : ℝ) : ℝ := Real.exp (-(x ^ 2) / (2 * s)) / √(2 * π * s)
def h (s x : ℝ) : ℝ := √s * deriv (g s) x
def density {V : Type*} [Fintype V] (β t : ℝ) (y : V → ℝ) : ℝ := ∏ i, g (β * t ^ 2) (y i)
end Heat

namespace Transfer
def shifted (r : ℝ → (V → ℝ) → ℝ≥0∞) (β t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, r t y * ENNReal.ofReal (Heat.density β t y)
end Transfer

namespace Grid
def tag (m : ℕ) (x : ℝ) : Fin (m+1) :=
  ⟨min ⌊((m : ℝ) + 1) * x⌋₊ m, Nat.lt_succ_of_le (min_le_right _ _)⟩
end Grid

namespace Atom
def total {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D] (G : Graph V E) (μ : V → D → ℝ)
    (σ : V → D → ℂ) (F : E → D × D → ℂ) : ℂ :=
  ∑ x : V → D, (∏ i, (μ i (x i) : ℂ) * σ i (x i)) *
    ∏ e, F e (x (G.left e), x (G.right e))
end Atom

namespace ContinuousGrid
open Transfer

def symbol (n m : ℕ) (x : ℝ) : Fin (m+2) :=
  if x ∈ Ico (-(n:ℝ)) n then (Grid.tag m ((x+n)/(((2:ℕ):ℝ)*n))).succ else 0

def pad (m : ℕ) (U : Fin (m+1) × Fin (m+1) → ℂ) (i j : Fin (m+2)) : ℂ :=
  Fin.cases 0 (fun a => Fin.cases 0 (fun b => U (a,b)) j) i

def fibre (n m : ℕ) (f : ℝ → ℝ) (p : ℝ) (a : Fin (m+2)) : ℝ → ℝ :=
  (symbol n m ⁻¹' {a}).indicator (fun x => f (x-p))

def shiftFactor (P : Set V) (t : ℝ) (i : V) (x : ℝ) : ℝ :=
  if i ∈ P then Heat.h (t^2) x else Heat.g (((2:ℕ):ℝ)*t^2) x

def shiftMass (n m : ℕ) (t p : ℝ) (a : Fin (m+2)) : ℝ :=
  ∫ x, fibre n m (Heat.g (((2:ℕ):ℝ)*t^2)) p a x

def shiftWeight (n m : ℕ) (P : Set V) (t p : ℝ) (i : V) (a : Fin (m+2)) : ℝ :=
  ∫ x, fibre n m (shiftFactor P t i) p a x

def shiftMask (n m : ℕ) (P : Set V) (t p : ℝ) (i : V) (a : Fin (m+2)) : ℝ :=
  if i ∈ P then shiftWeight n m P t p i a / shiftMass n m t p a else 1

def unitShiftMask (n m : ℕ) (P : Set V) (t p : ℝ) (i : V) (a : Fin (m+2)) : ℝ :=
  shiftMask n m P t p i a / Real.sqrt ((2:ℕ):ℝ)

def unitShiftTable (n m : ℕ) (G : Graph V E) (P : Set V) (L : Forms V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (t : ℝ) (y : V → ℝ) (z : Plane) : ℂ :=
  Atom.total G (fun i => shiftMass n m t (L i z + y i))
    (fun i a => (unitShiftMask n m P t (L i z + y i) i a : ℂ))
    (fun e a => pad m (U e) a.1 a.2)

def areas (n m : ℕ) (S : E → Finset (Fin (m+1) × Fin (m+1))) (i : E) : ℝ :=
  (S i).card * (((2:ℕ):ℝ) * (n:ℝ) / ((m:ℝ)+1)) ^ 2

def RealWindows [Nonempty E] (G : Graph V E) (P : Set V) (L : Forms V) (c M k : ℝ) : Prop :=
  ∀ n j : ℕ, 0 < n →
    let m := 2^j - 1
    ∀ S : E → Finset (Fin (m+1) × Fin (m+1)), (∀ i, (S i).Nonempty) →
    ∀ U : E → Fin (m+1) × Fin (m+1) → ℂ,
      (∀ i x, ‖U i x‖ ≤ 1) → (∀ i x, x ∉ S i → U i x = 0) →
      (∀ i x, (U i x).im = 0) → ∀ β : ℝ, 1 < β →
      ∀ a b : ℝ, 0 < a → a ≤ b →
      (∫⁻ t in Ioc a b, shifted (fun t y => ∫⁻ z, ‖unitShiftTable n m G P L U t y z‖ₑ)
        β t * ENNReal.ofReal t⁻¹) ≤ ENNReal.ofReal ((1+β)^c) *
        (ENNReal.ofReal M * ENNReal.ofReal (restrictedCost k (areas n m S)))

def GaussianBound (G : Graph V E) (L : Forms V) : Prop :=
  letI : Nonempty E := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.zero_lt_succ 1) G.many)
  ∃ c M k : ℝ, 0 ≤ c ∧ 0 ≤ M ∧ 0 < k ∧ ∀ P, Selected G P → RealWindows G P L c M k

end ContinuousGrid

theorem continuous_from_gaussian (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : Transverse G L → Holder p → ContinuousGrid.GaussianBound G L) :
    TheoremTwo G L p := by
  sorry

end Entangled
