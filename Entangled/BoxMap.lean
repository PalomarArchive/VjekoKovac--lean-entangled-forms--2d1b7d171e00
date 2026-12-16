module

public import Entangled.Matching
public import Entangled.Extension

@[expose] public section

/-! Local forms descend to the quotient spaces of complex Lᵖ functions.
All maps here are multilinear over ℝ, including the later signed averages. -/
noncomputable section
namespace Entangled
open MeasureTheory Finset
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

abbrev InputSpace (p : E → ℝ) (i : E) : Type := Lp ℂ (ENNReal.ofReal (p i)) square

def vals {p : E → ℝ} (m : ∀ i, InputSpace p i) (i : E) : Plane → ℂ := m i

def localDyad (G : Graph V E) (σ : Path V q → V → Fin q → ℂ) (F : E → Plane → ℂ)
    (t : Path V q) : ℂ := ∫ x, graphProduct G F x * mask σ t x ∂boxMeasure t

theorem local_congr (G : Graph V E) (hq : 2 ≤ q) (σ : Path V q → V → Fin q → ℂ)
    {F H : E → Plane → ℂ} (h : ∀ i, F i =ᵐ[square] H i) :
    localDyad G σ F = localDyad G σ H := by
  funext t
  apply integral_congr_ae
  have he (i : E) : (F i ∘ edge G i) =ᵐ[boxMeasure t] H i ∘ edge G i :=
    (show QuasiMeasurePreserving (edge G i) (boxMeasure t) square from
      ⟨measurable_edge G i, box_edge_ac G hq t i⟩).ae_eq_comp (h i)
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact congrArg (· * mask σ t x) (prod_congr rfl fun i _ => hx i)

theorem local_integrable (G : Graph V E) (hq : 2 ≤ q) {p : E → ℝ} (hp : Holder p)
    {P : Set V} {σ : Path V q → V → Fin q → ℂ} (hs : Signs P σ)
    (m : ∀ i, InputSpace p i) (t : Path V q) :
    Integrable (fun x => graphProduct G (vals m) x * mask σ t x) (boxMeasure t) := by
  refine (box_integrable G hq _ hp _ (fun i => Lp.memLp (m i)) t).mul_bdd
    (measurable_mask σ t).aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall ?_)
  intro x
  simpa only [← ofReal_norm, ENNReal.ofReal_le_one] using mask_bound hq hs t x

omit [Fintype V] [DecidableEq V] in
theorem vals_split [DecidableEq E] (G : Graph V E) {p : E → ℝ}
    (m : ∀ i, InputSpace p i) (i : E) (a : InputSpace p i) (x : V → ℝ) :
    graphProduct G (vals (Function.update m i a)) x =
      (∏ j ∈ univ.erase i, vals m j (edge G j x)) * a (edge G i x) := by
  rw [graphProduct, ← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · exact prod_congr rfl fun j hj => by rw [vals, Function.update_of_ne (ne_of_mem_erase hj), vals]
  · rw [vals, Function.update_self]

def boxMap (G : Graph V E) (hq : 2 ≤ q) {p : E → ℝ} (hp : Holder p)
    {P : Set V} {σ : Path V q → V → Fin q → ℂ} (hs : Signs P σ) (t : Path V q) :
    MultilinearMap ℝ (InputSpace p) ℂ where
  toFun m := localDyad G σ (vals m) t
  map_update_add' := by
    intro _ m i a b
    have H : QuasiMeasurePreserving (edge G i) (boxMeasure t) square :=
      ⟨measurable_edge G i, box_edge_ac G hq t i⟩
    unfold localDyad
    rw [← integral_add (local_integrable G hq hp hs (Function.update m i a) t)
      (local_integrable G hq hp hs (Function.update m i b) t)]
    apply integral_congr_ae
    filter_upwards [H.ae_eq_comp (Lp.coeFn_add a b)] with x hx
    simp only [Function.comp_apply, Pi.add_apply] at hx
    simp only [vals_split, hx, mul_add, add_mul]
  map_update_smul' := by
    intro _ m i c a
    have H : QuasiMeasurePreserving (edge G i) (boxMeasure t) square :=
      ⟨measurable_edge G i, box_edge_ac G hq t i⟩
    unfold localDyad
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [H.ae_eq_comp (Lp.coeFn_smul c a)] with x hx
    simp only [Function.comp_apply, Pi.smul_apply] at hx
    simp only [vals_split, hx, mul_smul_comm, smul_mul_assoc]

theorem finite_cost (G : Graph V E) (hq : 2 ≤ q) {p : E → ℝ} (hp : Holder p)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    {P : Set V} {σ : Path V q → V → Fin q → ℂ} (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : Inputs p F square) (N : ℕ) :
    ∑ n ∈ range N, average w (boxCost G σ F) n [] =
      ENNReal.ofReal (∑ n ∈ range N, level w n [] (charge G σ F)) := by
  have hpos : ∀ t, 0 ≤ charge G σ F t := fun _ => norm_nonneg _
  simp_rw [cost_eq G hq hp hs F hF, average_ofReal w hw.nonneg _ hpos]
  exact (ENNReal.ofReal_sum_of_nonneg
    (fun n _ => level_nonneg w hw.nonneg _ hpos n [])).symm

theorem lp_depth_bound (G : Graph V E) (hq : 2 ≤ q) {p : E → ℝ} (hp : Holder p)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    {P : Set V} {σ : Path V q → V → Fin q → ℂ} (hs : Signs P σ)
    (N : ℕ) (m : ∀ i, InputSpace p i) :
    ∑ n ∈ range N, level w n [] (charge G σ (vals m)) ≤ N * ∏ i, ‖m i‖ := by
  have hF : Inputs p (vals m) square := fun i => Lp.memLp (m i)
  have h := dyadic_truncation G hq p hp w hw P σ hs _ hF N
  rw [finite_cost G hq hp w hw hs _ hF N] at h
  have hpos : ∀ t, 0 ≤ charge G σ (vals m) t := fun _ => norm_nonneg _
  have aux := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (normProduct_lt_top hF).ne) h
  rw [ENNReal.toReal_ofReal (sum_nonneg (fun n _ => level_nonneg w hw.nonneg _ hpos n [])),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, normProduct, ENNReal.toReal_prod] at aux
  exact aux

end Entangled
