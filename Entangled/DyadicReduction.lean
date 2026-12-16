module

public import Entangled.BoxMap
public import Entangled.Phase

@[expose] public section

/-! Theorem 1 follows from the uniform restricted estimate of (2.1).
This reduction uses actual graph integrals and simple inputs bounded
by indicators. It does not assume continuity of the signed truncations. -/
noncomputable section
namespace Entangled
open MeasureTheory Finset
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

def signedMap (G : Graph V E) (hq : 2 ≤ q) {p : E → ℝ} (hp : Holder p)
    (w : Path V q → Digit V q → ℝ)
    {P : Set V} {σ : Path V q → V → Fin q → ℂ} (hs : Signs P σ)
    (N : ℕ) (u : Path V q → ℂ) : MultilinearMap ℝ (InputSpace p) ℝ where
  toFun m := sumSigned w N u (fun t => boxMap G hq hp hs t m)
  map_update_add' := by
    intro _ m i x y
    simp_rw [MultilinearMap.map_update_add]
    exact sumSigned_add w N u (fun t => boxMap G hq hp hs t (Function.update m i x))
      (fun t => boxMap G hq hp hs t (Function.update m i y))
  map_update_smul' := by
    intro _ m i c x
    simp_rw [MultilinearMap.map_update_smul]
    exact sumSigned_smul w N u c (fun t => boxMap G hq hp hs t (Function.update m i x))

/-- Uniform in the signs, laws, supports and depth. The indicators can
have any positive area and the simple inputs may be complex. -/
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

theorem dyadic_reduction [Nonempty E] (G : Graph V E) (q : ℕ) (p : E → ℝ)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 < C) (h : RestrictedDyadic G q A C) :
    TheoremOne G q p := by
  classical
  rw [dyadic_iff]
  intro hq hp
  let : ∀ i, Fact (1 ≤ ENNReal.ofReal (p i)) :=
    fun i => ⟨ENNReal.one_le_ofReal.mpr (hp.interior i).le⟩
  have ht : ∑ i, (p i)⁻¹ = 1 := by simpa only [one_div] using hp.total
  obtain ⟨B,hB,hT⟩ := lpRestrictedToStrong.{0,0,0,0} p hp.interior ht hC
  refine ⟨A*B, mul_nonneg hA hB.le, ?_⟩
  intro P hP w hw σ hs F hF N
  let m : ∀ i, InputSpace p i := fun i => (hF i).toLp (F i)
  obtain ⟨u,hu,hu'⟩ := sumSigned_exists w N (localDyad G σ F)
  let T : ContinuousMultilinearMap ℝ (InputSpace p) ℝ :=
    (signedMap G hq hp w hs N u).mkContinuous N (fun x => by
      rw [Real.norm_eq_abs]
      exact (sumSigned_le w N u (localDyad G σ (vals x)) hw.nonneg hu).trans
        (lp_depth_bound G hq hp w hw hs N x))
  have hr (S : E → Set Plane) (g : ∀ i, InputSpace p i) (hg : ∀ i, SimplePiece (g i) (S i)) :
      ‖T g‖ ≤ A * restrictedCost C (fun i => square.real (S i)) := by
    choose H he hb hz using fun i => (hg i).2.2.2
    change ‖sumSigned w N u (localDyad G σ (vals g))‖ ≤ _
    rw [Real.norm_eq_abs, ← local_congr G hq σ (F := fun i => H i) (H := vals g) he]
    exact (sumSigned_le _ _ _ _ hw.nonneg hu).trans
      (h P hP w hw σ hs N S (fun i => (hg i).1) (fun i => (hg i).2.1)
        (fun i => (hg i).2.2.1) H hb hz)
  have he := hT Plane square ℂ ℝ T A hA hr m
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

end Entangled
