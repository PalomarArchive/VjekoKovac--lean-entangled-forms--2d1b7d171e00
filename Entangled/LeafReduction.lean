module

public import Entangled.LeafReductionBase

/-!
# Density and orientation for the continuous form with two edges

At positive finite truncations, the continuous multilinear operator from
Section 2 allows passage from Schwartz edge inputs to arbitrary equivalence
classes. Constants are uniform over all truncations, so exhaustion gives
the full positive scale axis. The endpoints can be reordered separately,
and only finitely many sets of selected vertices occur.
-/

@[expose] public noncomputable section
namespace Entangled
open MeasureTheory Set ContinuousReduction
open scoped ENNReal SchwartzMap

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

section Density

local instance : (volume : Measure Plane).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Continuity of the truncated operator extends the estimate by density,
preserving its constant and unrestricted dependence on center and scale. -/
theorem LeafBound.extend {G : Graph V E} {L : Forms V} {P : Set V} {e f : E} {B : ℝ}
    (h : LeafBound G L P e f B) (ht : Transverse G L) (hp : Holder (fun _ : E => (2 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Family V, Admissible P φ → Controlled φ (Fintype.card V + 3) B →
    ∀ F : E → Plane → ℂ, Inputs (fun _ => 2) F volume →
      continuousCost G L φ F (Ioi 0) ≤ ENNReal.ofReal C *
        (eLpNorm (F e) 2 volume * eLpNorm (F f) 2 volume) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro φ had hc F hF
  apply (continuous_exhaustion G L φ F _).mpr
  intro a b ha hab
  let p (_ : E) := (2:ℝ)
  let : Fact (1 ≤ ENNReal.ofReal (2:ℝ)) := ⟨by norm_num⟩
  have hc' : Controlled φ (Fintype.card V + 1) B :=
    fun k hk n hn => hc k (by omega) n (by omega)
  let D : Data G L φ p a b := ⟨ht,hp,P,had,B,hc',ha,hab⟩
  let S (i : E) : 𝓢(Plane,ℂ) → EdgeLp p i :=
    fun u => u.toLp (ENNReal.ofReal (p i)) volume
  have hd : DenseRange (Pi.map S) := by
    refine DenseRange.piMap fun i => ?_
    exact SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  let U := {g : ∀ i, EdgeLp p i | ‖operator D g‖ ≤ C * (‖g e‖ * ‖g f‖)}
  have hclosed : IsClosed U :=
    isClosed_le (operator D).coe_continuous.norm
      (continuous_const.mul ((continuous_apply e).norm.mul (continuous_apply f).norm))
  have ineq (g : ∀ i, EdgeLp p i) :
      g ∈ U ↔ continuousCost G L φ (rep g) (Ioc a b) ≤ ENNReal.ofReal C *
        (eLpNorm (rep g e) 2 volume * eLpNorm (rep g f) 2 volume) := by
    change ‖operator D g‖ ≤ C * (‖g e‖ * ‖g f‖) ↔ _
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * (‖g e‖ * ‖g f‖)),
      ofReal_norm, operator_norm D, ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm, ofReal_norm, Lp.enorm_def, Lp.enorm_def]
    simp [p, rep]
  have hr : Set.range (Pi.map S) ⊆ U := by
    rintro _ ⟨u, rfl⟩
    rw [ineq]
    have he (i : E) : rep (Pi.map S u) i =ᵐ[volume] (u i : Plane → ℂ) :=
      (u i).coeFn_toLp (ENNReal.ofReal (p i)) volume
    rw [cost_congr ht φ ha b he, eLpNorm_congr_ae (he e), eLpNorm_congr_ae (he f)]
    exact (continuous_exhaustion G L φ _ _).mp
      (h φ had hc (fun i => u i) (fun i => (u i).continuous)
        (fun i => ⟨_, fun x => (u i).norm_le_seminorm ℝ x⟩) (fun i => (u i).memLp 2)) a b ha hab
  let g (i : E) : EdgeLp p i := (hF i).toLp (F i)
  have he (i : E) : F i =ᵐ[volume] rep g i := (hF i).coeFn_toLp.symm
  rw [cost_congr ht φ ha b he, eLpNorm_congr_ae (he e), eLpNorm_congr_ae (he f)]
  exact (ineq g).mp (closure_minimal hr hclosed (hd g))

end Density

omit [Fintype V] in
theorem orient_transverse (G : Graph V E) (i : V) {L : Forms V} (ht : Transverse G L) :
    Transverse (orient G i) L := by
  intro e
  by_cases h : G.right e = i
  · let S : Plane →ₗ[ℝ] Plane := (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
    have hS : LinearMap.det S ≠ 0 := by
      have hh : S.comp S = LinearMap.id := by ext <;> rfl
      have he := congrArg LinearMap.det hh
      rw [LinearMap.det_comp, LinearMap.det_id] at he
      intro hz
      simp [hz] at he
    have he : edgeMap (orient G i) L e = S.comp (edgeMap G L e) := by
      ext <;> simp [edgeMap,orient,h,S]
    rw [he, LinearMap.det_comp]
    exact mul_ne_zero hS (ht e)
  · simpa only [edgeMap, orient, ite_eq_right h] using ht e

theorem LeafBound.unorient (G : Graph V E) (i : V)
    {L : Forms V} {P : Set V} {e f : E} {B : ℝ}
    (h : LeafBound (orient G i) L P e f B) : LeafBound G L P e f B := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro φ had hc F hcon hb hF
  have hm : MeasurePreserving (Prod.swap : Plane → Plane) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hF' (j : E) : MemLp (reinput G i F j) 2 volume := by
    unfold reinput
    split
    · exact (hF j).comp_measurePreserving hm
    · exact hF j
  have hn (j : E) : eLpNorm (reinput G i F j) 2 volume = eLpNorm (F j) 2 volume := by
    unfold reinput
    split
    · exact eLpNorm_comp_measurePreserving (hF j).aestronglyMeasurable hm
    · rfl
  have hb' (j : E) : ∃ M : ℝ, ∀ x, ‖reinput G i F j x‖ ≤ M := by
    obtain ⟨M,hM⟩ := hb j
    use M
    intro x
    unfold reinput
    split <;> exact hM _
  have hcon' (j : E) : Continuous (reinput G i F j) := by
    unfold reinput
    split
    · exact (hcon j).comp continuous_swap
    · exact hcon j
  have hlocal (z : Plane) (T : ℝ) : localForm (orient G i) L φ (reinput G i F) z T =
      localForm G L φ F z T := by
    funext x
    rw [localForm, localForm, orient_product]
  simpa only [continuousCost, scaleCost, hlocal, hn] using
    h φ had hc (reinput G i F) hcon' hb' hF'

omit [Fintype V] in
theorem orient_pair (G : Graph V E) (i : V) (e : E) :
    ({(orient G i).left e, (orient G i).right e} : Set V) = {G.left e, G.right e} := by
  simp only [orient]
  split
  · exact Set.pair_comm _ _
  · rfl

omit [Fintype V] [DecidableEq V] in
/-- Each selection has two distinct leaves on opposite edges.
Their existence follows from the hypotheses on selections and isolated
vertices whether the edges meet or not. -/
theorem selected_leaf (G : Graph V E) (e f : E) (hall : ∀ g, g = e ∨ g = f)
    (P : Set V) (hP : Selected G P) :
    ∃ i ∈ P, i ∈ ({G.left e,G.right e} : Set V) ∧ i ∉ ({G.left f,G.right f} : Set V) := by
  obtain ⟨i,hi,hf⟩ := Set.not_subset.mp (hP f)
  obtain ⟨g,hg⟩ := G.incident i
  refine ⟨i, hi, ?_, hf⟩
  rcases hall g with rfl | rfl
  · simpa using hg
  · exact False.elim (hf (by simpa using hg))

theorem leaf_reduction (G : Graph V E) (L : Forms V) (hcard : Fintype.card E = 2)
    (h : ∀ H : Graph V E, Transverse H L → ∀ e f : E, e ≠ f → (∀ g, g = e ∨ g = f) →
      ∀ P : Set V, Selected H P → H.left e ∈ P → H.left f ∈ P →
        H.left e ≠ H.left f → H.left e ≠ H.right f → H.left f ≠ H.right e →
        ∀ B : ℝ, 0 ≤ B → LeafBound H L P e f B) :
    TheoremTwo G L (fun _ => 2) := by
  classical
  intro ht hp
  obtain ⟨e,f,hne,hset⟩ := Finset.card_eq_two.mp
    (show (Finset.univ : Finset E).card = 2 by simp [hcard])
  have hall (g : E) : g = e ∨ g = f := by simpa [hset] using Finset.mem_univ g
  refine ⟨Fintype.card V + 3, ?_⟩
  intro B hB
  have hb (P : Set V) (hP : Selected G P) : LeafBound G L P e f B := by
    obtain ⟨i,hi,hi₁,hi₂⟩ := selected_leaf G e f hall P hP
    obtain ⟨j,hj,hj₁,hj₂⟩ := selected_leaf G f e (fun g => (hall g).symm) P hP
    let H := orient (orient G i) j
    have hxe : ({H.left e,H.right e} : Set V) = {G.left e,G.right e} :=
      (orient_pair _ j e).trans (orient_pair G i e)
    have hxf : ({H.left f,H.right f} : Set V) = {G.left f,G.right f} :=
      (orient_pair _ j f).trans (orient_pair G i f)
    have he : H.left e = i := by
      have hh : (orient G i).right e ≠ j := by
        intro hh
        apply hj₂
        rw [← orient_pair G i e, hh]
        simp
      simp only [H, show (orient (orient G i) j).left e = (orient G i).left e from
        ite_eq_right hh, orient_left G i e hi₁]
    have hf : H.left f = j := orient_left _ _ f (by rw [orient_pair]; exact hj₁)
    rw [← hxf] at hi₂
    rw [← hxe] at hj₂
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hi₂ hj₂
    refine LeafBound.unorient G i (LeafBound.unorient (orient G i) j ?_)
    exact h H (orient_transverse _ j (orient_transverse G i ht)) e f hne hall P
      (orient_selected _ j P (orient_selected G i P hP)) (he ▸ hi) (hf ▸ hj)
      (by rw [he]; exact hi₂.1) (by rw [he]; exact hi₂.2)
      (by rw [hf]; exact hj₂.2) B hB
  choose C hC hbound using fun P : {P : Set V // Selected G P} => (hb P.1 P.2).extend ht hp
  obtain ⟨K,hK⟩ := Finite.exists_le C
  refine ⟨max 0 K, le_max_left _ _, ?_⟩
  intro P hP φ had hc F hF
  rw [normProduct, hset, Finset.prod_pair hne]
  simp only [ENNReal.ofReal_ofNat]
  exact (hbound ⟨P,hP⟩ φ had hc F hF).trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal ((hK _).trans (le_max_right _ _))) _)

end Entangled
