module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Comparator specification

This module imports Mathlib only. Its theorem declarations are specifications.
Solution is built separately and may not import this module. The general
infinite-scale assertions in Section 1 remain research targets.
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

def cell (a h : ℝ) : Measure ℝ :=
  ENNReal.ofReal h⁻¹ • (volume.restrict (Set.Ico a (a + h)))

def digitFn {q : ℕ} (a h : ℝ) (c : Fin q → ℂ) (x : ℝ) : ℂ :=
  ∑ d : Fin q, (Set.Ico (a + (d.val : ℝ) * (h / q))
    (a + (d.val : ℝ) * (h / q) + h / q)).indicator (fun _ => c d) x

abbrev Digit (V : Type) (q : ℕ) := V → Fin q
abbrev Path (V : Type) (q : ℕ) := List (Digit V q)
variable {q : ℕ}

structure Law (G : Graph V E) (w : Path V q → Digit V q → ℝ) : Prop where
  nonneg : ∀ t d, 0 ≤ w t d
  prob : ∀ t, ∑ d, w t d = 1
  pair : ∀ t e (k : Fin q × Fin q),
    (∑ d, if (d (G.left e), d (G.right e)) = k then w t d else 0) = 1 / (q : ℝ)^2

def width : Path V q → ℝ
  | [] => 1
  | _ :: t => width t / q

def base : Path V q → V → ℝ
  | [], _ => 0
  | d :: t, i => base t i + ((d i).val : ℝ) * (width t / q)

def boxMeasure (t : Path V q) : Measure (V → ℝ) :=
  Measure.pi (fun i => cell (base t i) (width t))

def square : Measure Plane := (cell 0 1).prod (cell 0 1)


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

def envelope {V : Type} [Fintype V] (v : V → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (Fintype.card V + 1)) *
    ENNReal.ofReal ((1 + ‖v‖) ^ (-((Fintype.card V + 1 : ℕ) : ℝ)))

def jac (G : Graph V E) (L : Forms V) (e : E) : ℝ≥0∞ :=
  ENNReal.ofReal |(LinearMap.det (edgeMap G L e))⁻¹|

def factor (G : Graph V E) (L : Forms V) (p : E → ℝ) (B : ℝ) : ℝ≥0∞ :=
  (∏ e, jac G L e ^ (1 / p e)) * (ENNReal.ofReal B * ∫⁻ v : V → ℝ, envelope v)

def pairGraph : Graph (Bool × Bool) Bool where
  left e := (e, false)
  right e := (e, true)
  distinct := by simp
  simple := by
    intro e f hef
    change ({(e, false), (e, true)} : Set (Bool × Bool)) = {(f, false), (f, true)} at hef
    have h : (e, false) ∈ ({(f, false), (f, true)} : Set (Bool × Bool)) := by rw [← hef]; simp
    simpa using h
  incident := by rintro ⟨e, b⟩; exact ⟨e, by cases b <;> simp⟩
  many := by simp

def pairForms : Forms (Bool × Bool) :=
  fun i ↦ if i.2 then LinearMap.snd ℝ ℝ ℝ else LinearMap.fst ℝ ℝ ℝ

def PairKernel (φ : Family (Bool × Bool)) (ψ χ : 𝓢(Plane, ℂ)) : Prop :=
  ∀ z T, 0 < T → ∀ v, φ z T v =
    ψ (v (false,false), v (false,true)) * χ (v (true,false), v (true,true))

def pairData (f g : Plane → ℂ) : Bool → Plane → ℂ :=
  fun e => if e then g else f

/-- The remaining assertions for the paper. These names denote propositions only. -/
def TheoremOne (G : Graph V E) (q : ℕ) (p : E → ℝ) : Prop :=
  2 ≤ q → Holder p → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Set V), Selected G P →
    ∀ (w : Path V q → Digit V q → ℝ), Law G w →
    ∀ (σ : Path V q → V → Fin q → ℂ), Signs P σ →
    ∀ (F : E → Plane → ℂ), Inputs p F square →
      dyadic G w σ F ≤ ENNReal.ofReal C * normProduct p F square

def TheoremTwo (G : Graph V E) (L : Forms V) (p : E → ℝ) : Prop :=
  Transverse G L → Holder p → ∃ d : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : Set V, Selected G P →
    ∀ φ : Family V, Admissible P φ → Controlled φ d B →
    ∀ F : E → Plane → ℂ, Inputs p F volume →
      continuousCost G L φ F (Ioi 0) ≤ ENNReal.ofReal C * normProduct p F volume

def charge (G : Graph V E) (σ : Path V q → V → Fin q → ℂ)
    (F : E → Plane → ℂ) (t : Path V q) : ℝ :=
  ‖∫ x, graphProduct G F x * mask σ t x ∂boxMeasure t‖

section
variable {D : Type*} [Fintype D]
def level (p : List D → D → ℝ) : ℕ → List D → (List D → ℝ) → ℝ
  | 0, t, f => f t
  | n + 1, t, f => ∑ d, p t d * level p n (d :: t) f
end

section
open Finset
variable {I : Type*} [Fintype I] [Nonempty I]
def restrictedCost (C : ℝ) (n : I → ℝ) : ℝ :=
  let m := univ.inf' univ_nonempty n
  let M := univ.sup' univ_nonempty n
  m * Real.log (4 * (M / m)) ^ C
end

open Finset in
def RestrictedDyadic [Nonempty E] (G : Graph V E) (q : ℕ) (A C : ℝ) : Prop :=
  ∀ P : Set V, Selected G P →
  ∀ w : Path V q → Digit V q → ℝ, Law G w →
  ∀ σ : Path V q → V → Fin q → ℂ, Signs P σ →
  ∀ N : ℕ, ∀ S : E → Set Plane, (∀ e, MeasurableSet (S e)) →
  (∀ e, square (S e) ≠ 0) → (∀ e, square (S e) ≠ ∞) →
  ∀ F : E → SimpleFunc Plane ℂ, (∀ e x, ‖F e x‖ ≤ 1) →
  (∀ e x, x ∉ S e → F e x = 0) →
  (∑ n ∈ range N, level w n [] (charge G σ (fun e => F e))) ≤
    A * restrictedCost C (fun e => square.real (S e))

namespace ContinuousReduction
variable [Nonempty E]
def Restricted (G : Graph V E) (L : Forms V) (φ : Family V) (A C : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
  ∀ (S : E → Set Plane) (f : E → SimpleFunc Plane ℂ),
    (∀ i, MeasurableSet (S i) ∧ volume (S i) ≠ 0 ∧ volume (S i) ≠ ∞) →
    (∀ i x, ‖f i x‖ ≤ 1) → (∀ i x, x ∉ S i → f i x = 0) →
    continuousCost G L φ (fun i => f i) (Ioc a b) ≤
      ENNReal.ofReal (A * restrictedCost C (fun i => volume.real (S i)))
end ContinuousReduction

/-- All generations of the dyadic estimate, two edges, both exponents 2. -/
theorem dyadic_two_edges (G : Graph V E) (hcard : Fintype.card E = 2)
    (hq : 2 ≤ q) (P : Set V) (hP : Selected G P)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : ∀ i, MemLp (F i) 2 square) :
    dyadic G w σ F ≤ ∏ i, eLpNorm (F i) 2 square := by
  sorry

/-- All graphs, first N generations. No cancellation needed for this loss. -/
theorem dyadic_depth (G : Graph V E) (hq : 2 ≤ q) (p : E → ℝ) (hp : Holder p)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (P : Set V) (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : Inputs p F square) (N : ℕ) :
    ∑ n ∈ Finset.range N, average w (boxCost G σ F) n [] ≤ N * normProduct p F square := by
  sorry

omit [DecidableEq V] in
/-- All graphs, arbitrary positive interval of scales and general kernels.
The explicit factor is finite. The estimate incurs a logarithmic loss. -/
theorem continuous_window (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (p : E → ℝ) (hp : Holder p) (F : E → Plane → ℂ) (hF : Inputs p F volume)
    (φ : Family V) (B : ℝ) (hc : Controlled φ (Fintype.card V + 1) B)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    factor G L p B < ∞ ∧ continuousCost G L φ F (Ioc a b) ≤
      factor G L p B * normProduct p F volume * ENNReal.ofReal (Real.log (b / a)) := by
  sorry

/-- All positive scales for two disjoint edges seeing the same center.
Each fixed factor has zero integral over the plane. -/
theorem continuous_two_edges (ψ χ : 𝓢(Plane, ℂ))
    (hψ : (∫ x, ψ x) = 0) (hχ : (∫ x, χ x) = 0) :
    (∃ K : 𝓢((Bool × Bool) → ℝ, ℂ), PairKernel (fun _ _ => K) ψ χ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Family (Bool × Bool), PairKernel φ ψ χ →
    ∀ f g : Plane → ℂ, MemLp f 2 volume → MemLp g 2 volume →
      continuousCost pairGraph pairForms φ (pairData f g) (Ioi 0) ≤
        ENNReal.ofReal C * (eLpNorm f 2 volume * eLpNorm g 2 volume) := by
  sorry

/-- Conditional reduction, with a uniform simple-function hypothesis. -/
theorem dyadic_from_restricted [Nonempty E] (G : Graph V E) (q : ℕ) (p : E → ℝ)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 < C) (h : RestrictedDyadic G q A C) :
    TheoremOne G q p := by
  sorry

/-- Conditional reduction, including all positive scales and the finite
seminorm order. The displayed uniform estimate remains a hypothesis. -/
theorem continuous_from_restricted [Nonempty E] (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : Transverse G L → Holder p → ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, 0 ≤ A ∧
      ∀ P : Set V, Selected G P →
      ∀ φ : Family V, Admissible P φ → Controlled φ d B →
        ContinuousReduction.Restricted G L φ A C) :
    TheoremTwo G L p := by
  sorry

/-- Theorem 1 on every two-edge graph, for every admissible exponent pair. -/
theorem dyadic_two_exponents (G : Graph V E) (hcard : Fintype.card E = 2)
    (q : ℕ) (p : E → ℝ) : TheoremOne G q p := by
  sorry

/-- Theorem 1 on arbitrary finite matchings. -/
theorem dyadic_all_matchings (G : Graph V E)
    (hd : ∀ i j, i ≠ j →
      Disjoint ({G.left i, G.right i} : Set V) {G.left j, G.right j})
    (q : ℕ) (p : E → ℝ) : TheoremOne G q p := by
  sorry

/-- Theorem 2 at (2,2) on every two-edge graph, with general kernels. -/
theorem continuous_two_general (G : Graph V E) (L : Forms V)
    (hcard : Fintype.card E = 2) : TheoremTwo G L (fun _ => 2) := by
  sorry

/-- Theorem 1 on arbitrary finite stars, in either endpoint order. -/
theorem dyadic_all_stars (G : Graph V E) (i : V)
    (hi : ∀ e, i ∈ ({G.left e, G.right e} : Set V))
    (q : ℕ) (p : E → ℝ) : TheoremOne G q p := by
  sorry

namespace Grid

def tag (m : ℕ) (x : ℝ) : Fin (m+1) :=
  ⟨min ⌊((m : ℝ) + 1) * x⌋₊ m, Nat.lt_succ_of_le (min_le_right _ _)⟩

def mass (m : ℕ) (t : Path V q) (i : V) (b : Fin (m+1)) : ℝ :=
  (cell (base t i) (width t)).real (tag m ⁻¹' {b})

def form {V E : Type} {q : ℕ} [Fintype V] [DecidableEq V] [Fintype E] (G : Graph V E) (σ : Path V q → V → Fin q → ℂ) (m : ℕ)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (t : Path V q) : ℂ :=
  (Fintype.card (Digit V q) : ℝ)⁻¹ • ∑ d : Digit V q,
    (∑ a : V → Fin (m+1), (∏ i, mass m (d :: t) i (a i)) •
      (∏ e, U e (a (G.left e), a (G.right e)))) * ∏ i, σ t i (d i)

def Restricted [Nonempty E] (G : Graph V E) (q : ℕ) (A C : ℝ) : Prop :=
  ∀ P : Set V, Selected G P →
  ∀ w : Path V q → Digit V q → ℝ, Law G w →
  ∀ σ : Path V q → V → Fin q → ℂ, Signs P σ →
  ∀ N k : ℕ, N ≤ k →
    let m := q^k - 1
    ∀ S : E → Finset (Fin (m+1) × Fin (m+1)), (∀ i, (S i).Nonempty) →
    ∀ U : E → Fin (m+1) × Fin (m+1) → ℂ,
      (∀ i x, ‖U i x‖ ≤ 1) → (∀ i x, x ∉ S i → U i x = 0) →
      (∑ n ∈ Finset.range N, level w n [] (fun t => ‖form G σ m U t‖)) ≤
        A * restrictedCost C (fun i => (S i).card * (((m:ℝ)+1)⁻¹ ^ 2))

end Grid

/-- Finite tables suffice for (1.4). Both the mesh and the truncation
are arbitrary, and the restricted estimate is the hypothesis. -/
theorem dyadic_from_grids [Nonempty E] (G : Graph V E) (q : ℕ) (p : E → ℝ)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 < C) (h : Grid.Restricted G q A C) :
    TheoremOne G q p := by
  sorry

namespace Grid

def project (m : ℕ) (x : Plane) : Fin (m+1) × Fin (m+1) :=
  (tag m x.1, tag m x.2)

end Grid

namespace ContinuousGrid

def box (n : ℕ) : Set Plane := Ico (-(n:ℝ)) n ×ˢ Ico (-(n:ℝ)) n

def project (n m : ℕ) (x : Plane) : Fin (m+1) × Fin (m+1) :=
  Grid.project m ((x.1 + (n:ℝ)) / (((2:ℕ):ℝ)*n), (x.2 + (n:ℝ)) / (((2:ℕ):ℝ)*n))

def values (n m : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ) (i : E) : Plane → ℂ :=
  (box n).indicator (U i ∘ project n m)

/-- Uniform restricted estimate for the original kernel and arbitrary finite
scale interval. The support bound on each edge is the area of its cells. -/
def Tests [Nonempty E] (G : Graph V E) (L : Forms V) (φ : Family V) (A C : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
  ∀ n k : ℕ, 0 < n →
    let m := 2^k - 1
    ∀ S : E → Finset (Fin (m+1) × Fin (m+1)), (∀ i, (S i).Nonempty) →
    ∀ U : E → Fin (m+1) × Fin (m+1) → ℂ,
      (∀ i x, ‖U i x‖ ≤ 1) → (∀ i x, x ∉ S i → U i x = 0) →
      continuousCost G L φ (values n m U) (Ioc a b) ≤
        ENNReal.ofReal (A * restrictedCost C
          (fun i => (S i).card * (((2:ℕ):ℝ) * (n:ℝ) / ((m:ℝ) + 1)) ^ 2))

end ContinuousGrid

/-- Finite tables on expanding squares suffice for (1.7), assuming a
uniform restricted estimate for the original continuous kernels. -/
theorem continuous_from_grids [Nonempty E] (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : Transverse G L → Holder p → ∃ (d : ℕ) (C : ℝ), 0 < C ∧
      ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, 0 ≤ A ∧
      ∀ P : Set V, Selected G P →
      ∀ φ : Family V, Admissible P φ → Controlled φ d B → ContinuousGrid.Tests G L φ A C) :
    TheoremTwo G L p := by
  sorry

end Entangled
