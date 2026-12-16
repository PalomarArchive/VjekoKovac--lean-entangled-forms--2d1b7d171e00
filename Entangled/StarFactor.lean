module

public import Entangled.Path

/-!
# Disintegrating the local form on a star

After orienting every edge from the center to its leaf, first integrate over
the independent leaf coordinates in a box. The remaining one-dimensional
integral retains the entire dependence of the inputs on the shared variable.
-/

@[expose] public noncomputable section
namespace Entangled.Star
open MeasureTheory ProbabilityTheory PathDigits

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem leaf_ne (G : Graph V E) (i : V) (hi : ∀ e, G.left e = i) (e : E) :
    G.right e ≠ i := (hi e ▸ (G.distinct e).symm)

omit [Fintype V] [DecidableEq V] in
theorem leaf_injective (G : Graph V E) (i : V) (hi : ∀ e, G.left e = i) :
    Function.Injective G.right := by
  intro e f hef
  apply G.simple
  simp only [hi, hef]

omit [DecidableEq V] in
theorem projection (G : Graph V E) (i : V) (hi : ∀ e, G.left e = i)
    (hq : 2 ≤ q) (t : Path V q) :
    (boxMeasure t).map (fun x => (x i, fun e => x (G.right e))) =
      (μ i t).prod (Measure.pi (fun e => μ (G.right e) t)) := by
  classical
  have := box_probability hq t
  have hm : ∀ j, IsProbabilityMeasure (μ j t) := fun j => prob hq j t
  have h : iIndepFun (fun (j : V) (x : V → ℝ) => x j) (boxMeasure t) :=
    iIndepFun_pi (μ := fun j => μ j t) (X := fun _ => id) (fun _ => aemeasurable_id)
  have he (j : V) : (boxMeasure t).map (fun x => x j) = μ j t :=
    (measurePreserving_eval (fun j => μ j t) j).map_eq
  have hmap : (boxMeasure t).map (fun x e => x (G.right e)) =
      Measure.pi (fun e => μ (G.right e) t) := by
    have H := (h.precomp (leaf_injective G i hi)).map_fun_eq_pi_map
      (fun e => (measurable_pi_apply _).aemeasurable)
    simpa only [he] using H
  let S : Set V := {i}
  have ht (e : E) : G.right e ∈ Sᶜ := leaf_ne G i hi e
  have hi' : IndepFun (fun x : V → ℝ => x i) (fun x e => x (G.right e)) (boxMeasure t) :=
    (h.indepFun_set S Sᶜ disjoint_compl_right (fun j => measurable_pi_apply _)).comp
      (measurable_pi_apply (⟨i,rfl⟩ : S))
      (show Measurable (fun y : ↥(Sᶜ) → ℝ => fun e => y ⟨G.right e, ht e⟩) by
        exact Measurable.of_eval fun _ => measurable_pi_apply _)
  rw [hi'.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (Measurable.of_eval (fun e => measurable_pi_apply (G.right e))).aemeasurable, he, hmap]

theorem prod_vertices (G : Graph V E) (i : V) (hi : ∀ e, G.left e = i) (f : V → ℂ) :
    (∏ j, f j) = f i * ∏ e, f (G.right e) := by
  have he : Finset.univ = insert i (Finset.univ.image G.right) := by
    ext x
    obtain ⟨e,he⟩ := G.incident x
    rw [hi] at he
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact he.imp_right fun h => ⟨e,h.symm⟩
  have hn : i ∉ Finset.univ.image G.right := by
    simp [leaf_ne G i hi]
  rw [he, Finset.prod_insert hn, Finset.prod_image (leaf_injective G i hi).injOn]

omit [Fintype V] [DecidableEq V] in
theorem response_le (hq : 2 ≤ q) (P : Set V) (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : SimpleFunc Plane ℂ) (hF : ∀ z, ‖F z‖ ≤ 1) (j : V) (t : Path V q) (x : ℝ) :
    ‖modulated j F σ t x‖ ≤ density j F t x := by
  refine norm_integral_le_of_norm_le (leaf_int hq j F hF t x).norm
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (digitFn_norm_le_one _ (width_pos t hq) hq _ (hs.bound t j) _)

def response (G : Graph V E) (F : E → SimpleFunc Plane ℂ)
    (σ : Path V q → V → Fin q → ℂ) (t : Path V q) (x : ℝ) :=
  ∏ e, ‖modulated (G.right e) (F e) σ t x‖

omit [Fintype V] [DecidableEq V] in
theorem response_int (G : Graph V E) (i : V) (hq : 2 ≤ q)
    (P : Set V) (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → SimpleFunc Plane ℂ) (hF : ∀ e z, ‖F e z‖ ≤ 1)
    (s t : Path V q) : Integrable (response G F σ s) (μ i t) := by
  have := prob hq i t
  have hm (j : V) (f : SimpleFunc Plane ℂ) : Measurable (modulated j f σ s) := by
    have := prob hq j s
    let H := fun z : Plane => f z * digitFn (base s j) (width s) (σ s j) z.2
    have hh : Measurable H := f.measurable.mul ((measurable_digitFn _ _ _).comp measurable_snd)
    exact (hh.stronglyMeasurable.integral_prod_right' (ν := μ j s)).measurable
  have hr : Measurable (response G F σ s) :=
    Finset.measurable_fun_prod _ fun e _ => (hm _ _).norm
  refine (integrable_const (1:ℝ)).mono' hr.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  unfold response
  rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _))]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun e _ =>
    (response_le hq P σ hs (F e) (hF e) _ s x).trans (density_le hq _ _ (hF e) s x)

theorem charge_le (G : Graph V E) (i : V) (hi : ∀ e, G.left e = i) (hq : 2 ≤ q)
    (P : Set V) (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → SimpleFunc Plane ℂ) (hF : ∀ e z, ‖F e z‖ ≤ 1) (t : Path V q) :
    charge G σ (fun e => F e) t ≤ ∫ x, response G F σ t x ∂μ i t := by
  let ν (e : E) := μ (G.right e) t
  let π := fun x : V → ℝ => (x i, fun e => x (G.right e))
  let S (j : V) := digitFn (base t j) (width t) (σ t j)
  let H (e : E) (x y : ℝ) := F e (x,y) * S (G.right e) y
  let K (z : ℝ × (E → ℝ)) := S i z.1 * ∏ e, H e z.1 (z.2 e)
  have hν (e : E) : IsProbabilityMeasure (ν e) := prob hq _ _
  have := prob hq i t
  have hπ : Measurable π := (measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hm : (boxMeasure t).map π = (μ i t).prod (Measure.pi ν) := projection G i hi hq t
  have hS (j : V) : Measurable (S j) := measurable_digitFn _ _ _
  have hsb (j : V) (x : ℝ) : ‖S j x‖ ≤ 1 :=
    digitFn_norm_le_one _ (width_pos t hq) hq _ (hs.bound t j) _
  have hK : Measurable K := by
    refine ((hS i).comp measurable_fst).mul (Finset.measurable_fun_prod _ fun e _ => ?_)
    have he : Measurable (fun z : ℝ × (E → ℝ) => z.2 e) :=
      (measurable_pi_apply e).comp measurable_snd
    exact ((F e).measurable.comp (measurable_fst.prodMk he)).mul ((hS _).comp he)
  have hKi : Integrable K ((μ i t).prod (Measure.pi ν)) := by
    refine (integrable_const (1:ℝ)).mono' hK.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    unfold K
    rw [norm_mul, norm_prod]
    refine (mul_le_of_le_one_left (by positivity) (hsb i _)).trans
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_)
    intro e _
    unfold H
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hsb _ _)).trans (hF e _)
  have he (x : V → ℝ) : graphProduct G (fun e => F e) x * mask σ t x = K (π x) := by
    unfold graphProduct mask K H
    rw [prod_vertices G i hi, Finset.prod_mul_distrib]
    simp only [π,S,edge,hi]
    ring
  unfold charge
  simp_rw [he]
  rw [← integral_map hπ.aemeasurable hK.aestronglyMeasurable, hm, integral_prod K hKi]
  refine norm_integral_le_of_norm_le (response_int G i hq P σ hs F hF t t)
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖∫ y : E → ℝ, S i x * (∏ e, H e x (y e)) ∂Measure.pi ν‖ ≤ _
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun e => H e x), norm_mul, norm_prod]
  exact mul_le_of_le_one_left (by positivity) (hsb _ _)

end Entangled.Star
