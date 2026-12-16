module

public import Entangled.Interpolation
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Passing from restricted estimates on simple functions to Lᵖ

In the applications in Section 2, the target can be an L¹ space of local
forms on a finite truncation. Continuity at that truncation is required,
but its modulus need not be uniform.
-/

noncomputable section
namespace Entangled
open MeasureTheory Finset Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A simple representative bounded by the indicator of a measurable set. -/
def SimplePiece {p : ℝ≥0∞} (f : Lp W p μ) (s : Set X) : Prop :=
  MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ ∞ ∧
  ∃ g : SimpleFunc X W, (g : X → W) =ᵐ[μ] f ∧
    (∀ x, ‖g x‖ ≤ 1) ∧ (∀ x, x ∉ s → g x = 0)

/-- Realize the dyadic amplitude classes in Lᵖ, omitting null classes before
applying the restricted bound. The lower power sum is controlled directly by
the Bochner integral of the p-th power of the norm. -/
private theorem simpleLevels {p : ℝ} (hp : 0 < p)
    (F : Lp.simpleFunc W (ENNReal.ofReal p) μ) :
    ∃ (L : Finset ℤ) (S : ℤ → Set X) (U : ℤ → Lp W (ENNReal.ofReal p) μ),
      (∀ l ∈ L, SimplePiece (U l) (S l)) ∧
      (F : Lp W (ENNReal.ofReal p) μ) = (∑ l ∈ L, ((2 : ℝ) ^ (l + 1)) • U l) ∧
      (∑ l ∈ L, ((2 : ℝ) ^ l) ^ p * μ.real (S l)) ^ p⁻¹ ≤
        ‖(F : Lp W (ENNReal.ofReal p) μ)‖ := by
  classical
  let f := Lp.simpleFunc.toSimpleFunc F
  have hf : MemLp f (ENNReal.ofReal p) μ := Lp.simpleFunc.memLp F
  have hp₀ := (ENNReal.ofReal_pos.mpr hp).ne'
  have hh (v : W) : ∃ l : ℤ, v ≠ 0 → (2 : ℝ) ^ l ≤ ‖v‖ ∧ ‖v‖ < 2 ^ (l + 1) := by
    by_cases h : v ≠ 0
    · obtain ⟨l, hl⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr h) one_lt_two
      exact ⟨l, fun _ ↦ hl⟩
    · exact ⟨0, fun h' ↦ (h h').elim⟩
  choose b hb using hh
  let S (l : ℤ) := (f : X → W) ⁻¹' {v | v ≠ 0 ∧ b v = l}
  let L := (f.range.image b).filter (fun l ↦ μ (S l) ≠ 0)
  have hS (l : ℤ) : MeasurableSet (S l) := f.measurableSet_preimage _
  have htop (l : ℤ) : μ (S l) ≠ ∞ :=
    ((measure_mono (show S l ⊆ Function.support ⇑f from fun _ h ↦ h.1)).trans_lt
      (f.measure_support_lt_top_of_memLp hf hp₀ ENNReal.ofReal_ne_top)).ne
  let a (l : ℤ) := (2 : ℝ) ^ (l + 1)
  have ha (l : ℤ) : 0 < a l := by unfold a; positivity
  let g (l : ℤ) := (a l)⁻¹ • f.restrict (S l)
  have hg (l : ℤ) : MemLp (g l) (ENNReal.ofReal p) μ := by
    unfold g
    rw [SimpleFunc.coe_smul, SimpleFunc.coe_restrict _ (hS l)]
    exact (hf.indicator (hS l).nullMeasurableSet).const_smul _
  let U (l : ℤ) := (hg l).toLp (g l)
  have hgin (l : ℤ) (x : X) (hx : x ∈ S l) : g l x = (a l)⁻¹ • f x := by
    change ((a l)⁻¹ • f.restrict (S l)) x = _
    rw [SimpleFunc.smul_apply, SimpleFunc.coe_restrict f (hS l), Set.indicator_of_mem hx]
  have hgout (l : ℤ) (x : X) (hx : x ∉ S l) : g l x = 0 := by
    change ((a l)⁻¹ • f.restrict (S l)) x = _
    rw [SimpleFunc.smul_apply, SimpleFunc.coe_restrict f (hS l), Set.indicator_of_notMem hx, smul_zero]
  refine ⟨L, S, U, ?_, ?_, ?_⟩
  · intro l hl
    refine ⟨hS l, (mem_filter.mp hl).2, htop l, g l, (hg l).coeFn_toLp.symm, ?_, hgout l⟩
    intro x
    by_cases hx : x ∈ S l
    · rw [hgin l x hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ha l).le),
        inv_mul_le_iff₀ (ha l), mul_one]
      change f x ≠ 0 ∧ b (f x) = l at hx
      rw [← hx.2]
      exact (hb (f x) hx.1).2.le
    · rw [hgout l x hx, norm_zero]
      exact zero_le_one
  · have hnull : ∀ᵐ x ∂μ, ∀ l, x ∈ S l → μ (S l) ≠ 0 := by
      refine ae_all_iff.mpr fun l ↦ ?_
      by_cases hl : μ (S l) = 0
      · rw [ae_iff]
        simp [hl]
      · exact Eventually.of_forall fun _ _ ↦ hl
    have hg' : ∀ᵐ x ∂μ, ∀ l, (a l • U l : Lp W (ENNReal.ofReal p) μ) x = a l • g l x := by
      refine ae_all_iff.mpr fun l ↦ ?_
      filter_upwards [Lp.coeFn_smul (a l) (U l), (hg l).coeFn_toLp] with x hx hx'
      exact hx.trans (congrArg (fun v ↦ a l • v) hx')
    apply Lp.ext
    apply (Lp.simpleFunc.toSimpleFunc_eq_toFun F).symm.trans
    refine EventuallyEq.trans ?_ (Lp.coeFn_finsetSum L (fun l ↦ a l • U l)).symm
    filter_upwards [hnull, hg'] with x hx hx'
    rw [Finset.sum_apply]
    change f x = ∑ l ∈ L, (a l • U l : Lp W (ENNReal.ofReal p) μ) x
    by_cases hx₀ : f x = 0
    · rw [hx₀]
      symm
      exact sum_eq_zero fun l _ ↦ by
        rw [hx' l, hgout l x (fun h ↦ h.1 hx₀), smul_zero]
    · have hxl : x ∈ S (b (f x)) := ⟨hx₀, rfl⟩
      have hbl : b (f x) ∈ L :=
        mem_filter.mpr ⟨mem_image_of_mem _ (f.mem_range_self x), hx _ hxl⟩
      rw [sum_eq_single_of_mem _ hbl]
      · rw [hx', hgin _ x hxl, smul_inv_smul₀ (ha _).ne']
      · intro l _ hl
        rw [hx', hgout l x (fun h ↦ hl h.2.symm), smul_zero]
  · let G (l : ℤ) := (S l).indicator (fun _ ↦ ((2 : ℝ) ^ l) ^ p)
    have hG (l : ℤ) : Integrable (G l) μ :=
      (integrable_indicator_iff (hS l)).mpr (integrableOn_const (htop l))
    have hgl (l : ℤ) : ∫ x, G l x ∂μ = ((2 : ℝ) ^ l) ^ p * μ.real (S l) := by
      unfold G
      rw [integral_indicator_const _ (hS l), smul_eq_mul, mul_comm]
    have hpoint (x : X) : ∑ l ∈ L, G l x ≤ ‖f x‖ ^ p := by
      by_cases hex : ∃ l ∈ L, x ∈ S l
      · obtain ⟨l, hl, hxl⟩ := hex
        rw [sum_eq_single_of_mem _ hl]
        · unfold G
          rw [Set.indicator_of_mem hxl]
          change f x ≠ 0 ∧ b (f x) = l at hxl
          rw [← hxl.2]
          exact Real.rpow_le_rpow (by positivity) (hb _ hxl.1).1 hp.le
        · intro j _ hj
          exact Set.indicator_of_notMem (fun h ↦ hj (h.2.symm.trans hxl.2)) _
      · rw [sum_eq_zero (fun l hl ↦ Set.indicator_of_notMem (fun h ↦ hex ⟨l, hl, h⟩) _)]
        exact Real.rpow_nonneg (norm_nonneg _) _
    have hi := hf.integrable_norm_rpow hp₀ ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at hi
    have hpow : ∑ l ∈ L, ((2 : ℝ) ^ l) ^ p * μ.real (S l) ≤ ∫ x, ‖f x‖ ^ p ∂μ := by
      simp_rw [← hgl]
      rw [← integral_finsetSum L (fun l _ ↦ hG l)]
      exact integral_mono (integrable_finsetSum L (fun l _ ↦ hG l)) hi hpoint
    have heq : hf.toLp f = (F : Lp W (ENNReal.ofReal p) μ) :=
      Lp.ext (hf.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun F))
    rw [← heq, Lp.norm_toLp, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hp₀ ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    exact Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
      ENNReal.toReal_nonneg) hpow (inv_pos.mpr hp).le

variable {E : Type*} [Fintype E] [Nonempty E]

/-- Joint Lᵖ extension for the complete open Hölder range. The constant B
precedes the measure space, target, map and restricted bound. The proof
uses finite expansions, then the density of simple functions in each Lᵖ. -/
theorem lpRestrictedToStrong (p : E → ℝ) (hp : ∀ i, 1 < p i)
    (hs : ∑ i, (p i)⁻¹ = 1) {C : ℝ} (hC : 0 < C) :
    letI : ∀ i, Fact (1 ≤ ENNReal.ofReal (p i)) := fun i ↦ ⟨ENNReal.one_le_ofReal.mpr (hp i).le⟩
    ∃ B : ℝ, 0 < B ∧
      ∀ (Z : Type*) [MeasurableSpace Z] (ν : Measure Z)
        (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
        (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
        (T : ContinuousMultilinearMap ℝ (fun i ↦ Lp U (ENNReal.ofReal (p i)) ν) Y)
        (A : ℝ), 0 ≤ A →
      (∀ (S : E → Set Z) (g : ∀ i, Lp U (ENNReal.ofReal (p i)) ν),
        (∀ i, SimplePiece (g i) (S i)) →
        ‖T g‖ ≤ A * restrictedCost C (fun i ↦ ν.real (S i))) →
      ∀ F : ∀ i, Lp U (ENNReal.ofReal (p i)) ν,
        ‖T F‖ ≤ A * B * ∏ i, ‖F i‖ := by
  classical
  let : ∀ i, Fact (1 ≤ ENNReal.ofReal (p i)) := fun i ↦ ⟨ENNReal.one_le_ofReal.mpr (hp i).le⟩
  obtain ⟨B, hB, hbound⟩ := restrictedInterpolationUniform p hp hs hC
  refine ⟨B, hB, ?_⟩
  intro Z _ ν U _ _ Y _ _ T A hA hT F
  let M (i : E) := Lp U (ENNReal.ofReal (p i)) ν
  let Simple (i : E) := Lp.simpleFunc U (ENNReal.ofReal (p i)) ν
  let j (i : E) (x : Simple i) : M i := x
  have hd : DenseRange (Pi.map j) :=
    DenseRange.piMap (fun i ↦ Lp.simpleFunc.denseRange ENNReal.ofReal_ne_top)
  apply hd.induction_on (p := fun v ↦ ‖T v‖ ≤ A * B * ∏ i, ‖v i‖) F
  · exact isClosed_le T.cont.norm
      (continuous_const.mul (continuous_finsetProd univ (fun i _ ↦ (continuous_apply i).norm)))
  intro f
  choose L S g H using fun i ↦ simpleLevels (zero_lt_one.trans (hp i)) (f i)
  let n (i : E) (l : ℤ) := ν.real (S i l)
  have hn (i : E) (l : ℤ) (hl : l ∈ L i) : 0 < n i l :=
    ENNReal.toReal_pos ((H i).1 l hl).2.1 ((H i).1 l hl).2.2.1
  let G (i : E) (l : ℤ) := ((2 : ℝ) ^ (l + 1)) • g i l
  have hexp : T (Pi.map j f) = ∑ l ∈ Fintype.piFinset L, T (fun i ↦ G i (l i)) :=
    (congrArg T (funext fun i ↦ (H i).2.1)).trans (T.map_sum_finset G L)
  rw [hexp]
  calc
    _ ≤ ∑ l ∈ Fintype.piFinset L, ‖T (fun i ↦ G i (l i))‖ := norm_sum_le _ _
    _ ≤ A * ∑ l ∈ Fintype.piFinset L, (∏ i, (2 : ℝ) ^ (l i + 1)) *
          restrictedCost C (fun i ↦ n i (l i)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro l hl
      have h := hT (fun i ↦ S i (l i)) (fun i ↦ g i (l i))
        (fun i ↦ (H i).1 (l i) (Fintype.mem_piFinset.mp hl i))
      unfold G
      rw [T.map_smul_univ, norm_smul, Real.norm_of_nonneg
        (prod_nonneg fun i _ ↦ by positivity), mul_left_comm A]
      exact mul_le_mul_of_nonneg_left h (prod_nonneg fun _ _ ↦ by positivity)
    _ ≤ A * (B * ∏ i, (∑ l ∈ L i, ((2 : ℝ) ^ l) ^ p i * n i l) ^ (p i)⁻¹) :=
      mul_le_mul_of_nonneg_left (hbound L n hn) hA
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hB.le)
      exact prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg
        (sum_nonneg fun l hl ↦ mul_nonneg (by positivity) (hn i l hl).le) _) (fun i _ ↦ (H i).2.2)

end Entangled
