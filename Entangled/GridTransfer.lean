module

public import Entangled.ContinuousGrid
public import Entangled.Transfer

/-!
# Shifted Gaussians on a finite mesh suffice for the continuous graph bound

Apply the expansion on bounded, compactly supported tables before using
the finite-space interpolation and density argument. Neither of the
hypotheses below mentions general Lᵖ inputs. The decay order A only
has to work for one integer larger than the variance growth exponent.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Transfer
open scoped ENNReal

variable {V E : Type} [Fintype V]

theorem values_measurable (n m : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ) (i : E) :
    Measurable (values n m U i) :=
  ((measurable_of_finite (U i)).comp (project_measurable n m)).indicator (box_measurable n)

theorem values_le (n m : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (i : E) (x : Plane) :
    ‖values n m U i x‖ ≤ 1 := by
  by_cases h : x ∈ box n
  · rw [values, indicator_of_mem h]; exact hU i _
  · simp [values, h]

theorem values_inputs (p : E → ℝ) (n m : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) : Inputs p (values n m U) volume := by
  intro i
  apply (memLp_indicator_iff_restrict (box_measurable n).nullMeasurableSet).mpr
  exact MemLp.of_bound
    ((measurable_of_finite (U i)).comp (project_measurable n m)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun x => hU i _)

/-- Exhaust the scale variable of any nonnegative response. No continuity
or uniform bound at a single scale is needed. -/
theorem scales_of_windows (f : ℝ → ℝ≥0∞) (M : ℝ≥0∞)
    (h : ∀ a b : ℝ, 0 < a → a ≤ b →
      (∫⁻ t in Ioc a b, f t * ENNReal.ofReal t⁻¹) ≤ M) :
    scales f ≤ M := by
  let s (n : ℕ) := Ioc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)
  have hm : Monotone s := fun i j hij =>
    Ioc_subset_Ioc (inv_anti₀ (by positivity) (by gcongr)) (by gcongr)
  have hs : Ioi (0 : ℝ) = ⋃ n, s n := by
    ext t
    simp only [mem_Ioi, mem_iUnion, s, mem_Ioc]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (max t⁻¹ t)
      rw [max_lt_iff] at hn
      exact ⟨n, (inv_lt_comm₀ (by positivity) ht).mpr (by linarith), by linarith⟩
    · rintro ⟨n, hn, _⟩
      exact lt_trans (by positivity) hn
  unfold scales
  rw [hs, setLIntegral_iUnion_of_directed _ hm.directed_le]
  refine iSup_le fun n => h _ _ (by positivity) ?_
  exact (inv_le_one_of_one_le₀ (by simp)).trans (by simp)

variable [Fintype E] [Nonempty E]

/-- Support areas on a mesh of width 2n/(m+1). -/
def areas (n m : ℕ) (S : E → Finset (Fin (m+1) × Fin (m+1))) (i : E) : ℝ :=
  (S i).card * (((2:ℕ):ℝ) * (n:ℝ) / ((m:ℝ)+1)) ^ 2

/-- Restricted shifted Gaussian estimate. No arbitrary Schwartz family occurs here. -/
def ShiftTests (G : Graph V E) (P : Set V) (L : Forms V) (c M k : ℝ) : Prop :=
  ∀ n j : ℕ, 0 < n →
    let m := 2^j - 1
    ∀ S : E → Finset (Fin (m+1) × Fin (m+1)), (∀ i, (S i).Nonempty) →
    ∀ U : E → Fin (m+1) × Fin (m+1) → ℂ,
      (∀ i x, ‖U i x‖ ≤ 1) → (∀ i x, x ∉ S i → U i x = 0) →
      ∀ β : ℝ, 1 < β →
      scales (shifted (response G P L (values n m U)) β) ≤
        ENNReal.ofReal ((1+β)^c) * (ENNReal.ofReal M *
          ENNReal.ofReal (restrictedCost k (areas n m S)))


/-- §6.3 at fixed mesh, before interpolation. The exponent k belongs to
the support ratio, c controls the growth in β, and A controls decay. -/
theorem tests_of_shift (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (P : Set V) (φ : Family V) {c M k : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M)
    {A : ℕ} (hA : c < A) {K : ℝ} (hK : 0 ≤ K) (hg : ShiftTests G P L c M k)
    (hx : ∀ n m : ℕ, ∀ U : E → Fin (m+1) × Fin (m+1) → ℂ,
      (∀ i x, ‖U i x‖ ≤ 1) → Expansion G P L φ (values n m U) A K) :
    Tests G L φ (K * (2 * ((2:ℝ)^c / (A-c) * M))) k := by
  intro a b ha hab n j hn m S hS U hU hZ
  let F := values n m U
  have hF : Inputs (fun _ => 2) F volume := values_inputs _ _ _ _ hU
  have hpos : 0 < (A:ℝ)-c := sub_pos.mpr hA
  apply (continuous_exhaustion G L φ F _).mp _ a b ha hab
  refine (positive_transfer A c hc hA _ (measurable_response G P L ht F hF) _
    (ENNReal.ofReal K) (scaleCost G L φ F) (hg n j hn S hS U hU hZ)
      (expansion_bound G P L ht F hF φ hK (hx n m U hU))).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K * (2 * ((2:ℝ)^c / (A-c) * M))),
    ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul' hM]
  unfold areas
  norm_num [m, mul_assoc]

variable [DecidableEq V]

/-- The order and growth exponents precede the choice of seminorm bound.
Only a single order of coefficient decay is needed. -/
theorem theoremTwo_of_shift_tests (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : Transverse G L → Holder p →
      ∃ (c M k : ℝ) (A d : ℕ), 0 ≤ c ∧ 0 ≤ M ∧ 0 < k ∧ c < A ∧
        (∀ P, Selected G P → ShiftTests G P L c M k) ∧
        ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
        ∀ P, Selected G P → ∀ φ : Family V, Admissible P φ → Controlled φ d B →
        ∀ n m : ℕ, ∀ U : E → Fin (m+1) × Fin (m+1) → ℂ,
        (∀ i x, ‖U i x‖ ≤ 1) → Expansion G P L φ (values n m U) A K) :
    TheoremTwo G L p := by
  apply theoremTwo_of_grids
  intro ht hp
  obtain ⟨c,M,k,A,d,hc,hM,hk,hA,hg,hs⟩ := h ht hp
  refine ⟨d,k,hk,?_⟩
  intro B hB
  obtain ⟨K,hK,hx⟩ := hs B hB
  have hpos : 0 < (A:ℝ)-c := sub_pos.mpr hA
  refine ⟨K * (2 * ((2:ℝ)^c / (A-c) * M)), by positivity, ?_⟩
  intro P hP φ had hctrl
  exact tests_of_shift G L ht P φ hc hM hA hK (hg P hP) (hx P hP φ had hctrl)

end Entangled.ContinuousGrid
