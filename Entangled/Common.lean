module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Common data and the single-scale Hölder argument of Section 2. -/
noncomputable section
namespace Entangled

open MeasureTheory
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

variable {V E : Type} [Fintype E]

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

theorem absIntegral_le {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    absIntegral μ f ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
  unfold absIntegral
  split
  · exact enorm_integral_le_lintegral_enorm _
  · rename_i h
    exact le_of_eq (not_lt.mp (fun hlt => h ⟨hf, hlt⟩) |>.antisymm le_top)

theorem normProduct_lt_top {p : E → ℝ} {F : E → Plane → ℂ} {μ : Measure Plane}
    (h : Inputs p F μ) : normProduct p F μ < ∞ :=
  ENNReal.prod_lt_top fun e _ => (h e)

/-- The nonadjacent pair / triangle dichotomy at the start of Section 3. -/
def Joined (G : Graph V E) (a b : V) : Prop :=
  ∃ e, ({a,b} : Set V) = {G.left e, G.right e}

theorem selection_cases (G : Graph V E) (P : Set V) (h : Selected G P) :
    (∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ¬ Joined G a b) ∨
    (∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Joined G a b ∧ Joined G a c ∧ Joined G b c) := by
  classical
  by_cases hn : ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ¬ Joined G a b
  · exact .inl hn
  push Not at hn
  have he : Nonempty E := Fintype.card_pos_iff.mp (by have := G.many; omega)
  obtain ⟨e⟩ := he
  obtain ⟨a, ha, _⟩ := Set.not_subset.mp (h e)
  obtain ⟨f, hf⟩ := G.incident a
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp (h f)
  have hab : a ≠ b := fun heq => hb' (heq ▸ (by simpa using hf : a ∈ ({G.left f, G.right f} : Set V)))
  have hj := hn a ha b hb hab
  obtain ⟨g, hg⟩ := hj
  obtain ⟨c, hc, hc'⟩ := Set.not_subset.mp (h g)
  rw [← hg] at hc'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc'
  exact .inr ⟨a, ha, b, hb, c, hc, hab, Ne.symm hc'.1, Ne.symm hc'.2,
    ⟨g,hg⟩, hn a ha c hc (Ne.symm hc'.1), hn b hb c hc (Ne.symm hc'.2)⟩

theorem measurable_edge (G : Graph V E) (e : E) : Measurable (edge G e) :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

/-- Hölder on the entire joint space. Only the edge marginals matter.
The scaling constants are allowed to depend on the edge. -/
theorem joint_holder {X : Type} [MeasurableSpace X] (μ : Measure X) (ν : Measure Plane)
    (π : E → X → Plane) (c : E → ℝ≥0∞)
    (hm : ∀ e, Measurable (π e)) (hπ : ∀ e, μ.map (π e) = c e • ν)
    (p : E → ℝ) (hp : Holder p) (F : E → Plane → ℂ) (hF : Inputs p F ν) :
    (∫⁻ x, ‖∏ e, F e (π e x)‖ₑ ∂μ) ≤
      (∏ e, c e ^ (1 / p e)) * normProduct p F ν := by
  have hpos : ∀ e, 0 < p e := fun e => lt_trans zero_lt_one (hp.interior e)
  have hme : ∀ e, AEMeasurable (fun x => ‖F e (π e x)‖ₑ ^ p e) μ := by
    intro e
    have H : QuasiMeasurePreserving (π e) μ ν :=
      ⟨hm e, by rw [hπ e]; exact Measure.smul_absolutelyContinuous⟩
    exact ((hF e).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving H).enorm.pow_const _
  have aux := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ
    (f := fun e x => ‖F e (π e x)‖ₑ ^ p e) (fun e _ => hme e) hp.total
    (fun e _ => by have := hpos e; positivity)
  have heq : ∀ e (x : X), (‖F e (π e x)‖ₑ ^ p e) ^ (1 / p e) = ‖F e (π e x)‖ₑ := by
    intro e x
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (hpos e).ne', ENNReal.rpow_one]
  simp_rw [heq] at aux
  simp_rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _), ofReal_norm]
  apply aux.trans_eq
  unfold normProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hmap : AEMeasurable (fun y => ‖F e y‖ₑ ^ p e) (μ.map (π e)) := by
    rw [hπ e]
    exact ((hF e).aestronglyMeasurable.aemeasurable.enorm.pow_const _).mono_ac Measure.smul_absolutelyContinuous
  rw [← lintegral_map' hmap (hm e).aemeasurable, hπ, lintegral_smul_measure,
    smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by have := hpos e; positivity),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr (hpos e)).ne'
      ENNReal.ofReal_ne_top (hF e).aestronglyMeasurable, ENNReal.toReal_ofReal (hpos e).le]

end Entangled
