module

public import Entangled.Matching

/-!
# Factorization inside a matching box

Variables of disjoint edges form independent families for the product
interval measure. The law for moving between boxes plays no part here.
-/

@[expose] public noncomputable section
namespace Entangled
open MeasureTheory ProbabilityTheory

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

omit [DecidableEq V] in
theorem matching_integral (G : Graph V E)
    (hd : ∀ i j, i ≠ j → Disjoint ({G.left i,G.right i} : Set V) {G.left j,G.right j})
    (hq : 2 ≤ q) (t : Path V q) (g : E → Plane → ℂ) (hg : ∀ e, Measurable (g e))
    (s : Finset E) :
    (∫ x, ∏ e ∈ s, g e (edge G e x) ∂boxMeasure t) =
      ∏ e ∈ s, ∫ x, g e (edge G e x) ∂boxMeasure t := by
  classical
  have := box_probability hq t
  let μ : V → Measure ℝ := fun i => cell (base t i) (width t)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun _ => cell_probability _ (width_pos t hq)
  have hi : iIndepFun (fun (i : V) (x : V → ℝ) => x i) (boxMeasure t) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    let S : Set V := {G.left e, G.right e}
    let A (x : S → ℝ) := g e (x ⟨G.left e, by simp [S]⟩, x ⟨G.right e, by simp [S]⟩)
    have hL (j : s) : G.left j.val ∈ Sᶜ := fun hin =>
      Set.disjoint_left.mp (hd e j.val (fun h => he (h ▸ j.property))) hin (by simp)
    have hR (j : s) : G.right j.val ∈ Sᶜ := fun hin =>
      Set.disjoint_left.mp (hd e j.val (fun h => he (h ▸ j.property))) hin (by simp)
    let B (y : ↥(Sᶜ) → ℝ) := ∏ j ∈ s.attach,
      g j.val (y ⟨G.left j.val,hL j⟩, y ⟨G.right j.val,hR j⟩)
    have hA : Measurable A := (hg e).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    have hB : Measurable B := Finset.measurable_fun_prod _ fun j _ =>
      (hg j.val).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    have h := (hi.indepFun_set S Sᶜ disjoint_compl_right (fun i => measurable_pi_apply i)).comp hA hB
    have hb : (B ∘ (fun (x : V → ℝ) (i : ↥(Sᶜ)) => x i)) =
        (fun x => ∏ j ∈ s, g j (edge G j x)) := by
      funext x
      exact Finset.prod_attach s (fun j => g j (edge G j x))
    rw [hb] at h
    simp_rw [Finset.prod_insert he, ← ih]
    exact h.integral_fun_mul_eq_mul_integral ((hg e).comp (measurable_edge G e)).aestronglyMeasurable
      (Finset.measurable_fun_prod _ fun j _ => (hg j).comp (measurable_edge G j)).aestronglyMeasurable

theorem matching_prod_vertices (G : Graph V E)
    (hd : ∀ i j, i ≠ j → Disjoint ({G.left i,G.right i} : Set V) {G.left j,G.right j})
    (u : V → ℂ) : (∏ i, u i) = ∏ e, u (G.left e) * u (G.right e) := by
  let s (e : E) : Finset V := {G.left e,G.right e}
  have hs : Finset.univ.biUnion s = Finset.univ := by
    ext x
    obtain ⟨e,he⟩ := G.incident x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨e, by simpa [s] using he⟩
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset E)) s := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hx : x ∈ ({G.left i,G.right i} : Set V) := by simpa [s] using hxi
    exact Set.disjoint_left.mp (hd i j hij) hx
      (by simpa [s] using hxj)
  rw [← hs, Finset.prod_biUnion hdis]
  exact Finset.prod_congr rfl fun e _ => Finset.prod_pair (G.distinct e)

theorem many_factor (G : Graph V E)
    (hd : ∀ i j, i ≠ j → Disjoint ({G.left i,G.right i} : Set V) {G.left j,G.right j})
    (hq : 2 ≤ q) (P : Set V) (σ : Path V q → V → Fin q → ℂ) (_hs : Signs P σ)
    (F : E → SimpleFunc Plane ℂ) (_hF : ∀ e x, ‖F e x‖ ≤ 1) (t : Path V q) :
    charge G σ (fun i => F i) t = ∏ i,
      ‖∫ x, F i (edge G i x) * ((digitFn (base t (G.left i)) (width t) (σ t (G.left i))
        (x (G.left i))) * (digitFn (base t (G.right i)) (width t) (σ t (G.right i))
          (x (G.right i)))) ∂boxMeasure t‖ := by
  let U (i : V) := digitFn (base t i) (width t) (σ t i)
  let g (i : E) (x : Plane) := F i x * (U (G.left i) x.1 * U (G.right i) x.2)
  have hg (i : E) : Measurable (g i) := (F i).measurable.mul
    (((measurable_digitFn _ _ _).comp measurable_fst).mul
      ((measurable_digitFn _ _ _).comp measurable_snd))
  have he (x : V → ℝ) : graphProduct G (fun i => F i) x * mask σ t x =
      ∏ i, g i (edge G i x) := by
    unfold graphProduct mask
    rw [matching_prod_vertices G hd, ← Finset.prod_mul_distrib]
    rfl
  unfold charge
  simp_rw [he, matching_integral G hd hq t g hg, norm_prod]
  rfl

end Entangled
