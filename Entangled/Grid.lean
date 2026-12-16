module

public import Entangled.GridRestriction
public import Entangled.GridLimit
public import Entangled.GridCells
public import Entangled.GridLocal

/-!
# Reduction of (1.4) to finite tables

For the first N generations it suffices to test tables of side q^k
with k ≥ N. Only the finite sums and the masses of one-dimensional
cells enter the remaining restricted estimate. No rate of convergence
for the samples is required.
-/

@[expose] public noncomputable section
namespace Entangled.Grid
open MeasureTheory Filter Finset
open scoped ENNReal Topology SchwartzMap
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [Nonempty E]

def Restricted (G : Graph V E) (q : ℕ) (A C : ℝ) : Prop :=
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

theorem reduction (G : Graph V E) (q : ℕ) (p : E → ℝ) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 < C) (h : Restricted G q A C) :
    TheoremOne G q p := by
  classical
  rw [dyadic_iff]
  intro hq hp
  let : ∀ i, Fact (1 ≤ ENNReal.ofReal (p i)) :=
    fun i => ⟨ENNReal.one_le_ofReal.mpr (hp.interior i).le⟩
  have : IsFiniteMeasure square := by
    have := cell_probability 0 zero_lt_one
    unfold square
    infer_instance
  obtain ⟨B,hB,hT⟩ := grid_interpolation hp hC
  refine ⟨A*B, mul_nonneg hA hB.le, ?_⟩
  intro P hP w hw σ hs F hF N
  let m : ∀ i, InputSpace p i := fun i => (hF i).toLp (F i)
  obtain ⟨u,hu,hu'⟩ := sumSigned_exists w N (localDyad G σ F)
  let T : ContinuousMultilinearMap ℝ (InputSpace p) ℝ :=
    (signedMap G hq hp w hs N u).mkContinuous N (fun x => by
      rw [Real.norm_eq_abs]
      exact (sumSigned_le w N u (localDyad G σ (vals x)) hw.nonneg hu).trans
        (lp_depth_bound G hq hp w hw hs N x))
  let side (n : ℕ) := q^(N+n) - 1
  let r (n : ℕ) := corner (side n) ∘ project (side n)
  have hr (n : ℕ) : Measurable (r n) :=
    (measurable_of_finite _).comp (project_measurable _)
  have ht : ∀ᵐ x ∂square, Tendsto (fun n => r n x) atTop (𝓝 x) := by
    filter_upwards [corner_tendsto hq] with x hx
    exact hx.comp (tendsto_atTop_mono (f := id) (fun n => Nat.le_add_left n N) tendsto_id)
  have he : ‖T m‖ ≤ A * B * ∏ i, ‖m i‖ := by
    refine via_samples hp T (A*B) r hr ht ?_ m
    intro g n hg
    let l := side n
    let μ := square.map (project l)
    have hmp : MeasurePreserving (project l) square μ := ⟨project_measurable _, rfl⟩
    refine hT _ μ (project l) hmp T A hA ?_ (fun i => (g i) ∘ corner l) hg
    intro S hS U hU hZ v hv
    change ‖sumSigned w N u (localDyad G σ (vals v))‖ ≤ _
    rw [Real.norm_eq_abs, ← local_congr G hq σ (F := fun i => U i ∘ project l)
      (H := vals v) hv, local_eq G hq σ l U]
    refine (sumSigned_le _ _ _ _ hw.nonneg hu).trans ?_
    have hmass (i : E) : (∑ x ∈ S i, μ.real {x}) =
        (S i).card * (((l : ℝ)+1)⁻¹ ^ 2) := by
      simp [μ, project_mass]
    simp_rw [hmass]
    exact h P hP w hw σ hs N (N+n) (Nat.le_add_right _ _) S hS U hU hZ
  change ‖sumSigned w N u (localDyad G σ (vals m))‖ ≤ _ at he
  rw [local_congr G hq σ (F := vals m) (H := F) (fun i => (hF i).coeFn_toLp),
      hu', Real.norm_eq_abs] at he
  rw [finite_cost G hq hp w hw hs F hF N]
  refine (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans he)).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg hA hB.le),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  exact (ofReal_norm _).trans (Lp.enorm_toLp (hF i))

end Entangled.Grid
