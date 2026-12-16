module

public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Entangled.Targets
public import Entangled.Continuous

@[expose] public section

/-!
# Two disjoint edges with separated kernels

Four vertex variables are ordered as two copies of the plane. The center
coordinates agree on the two edges. A fixed kernel on each edge yields a
product of two wavelet coefficients at the same center and scale.
-/

noncomputable section
namespace Entangled
open MeasureTheory Set SchwartzMap
open scoped ENNReal

/-- Two ordered edges, indexed by the first bit. -/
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

/-- Each ordered edge sees the whole center plane. -/
def pairForms : Forms (Bool × Bool) :=
  fun i ↦ if i.2 then LinearMap.snd ℝ ℝ ℝ else LinearMap.fst ℝ ℝ ℝ

def pairInput (g h : 𝓢(Plane, ℂ)) : Bool → Plane → ℂ :=
  fun e ↦ if e then h else g

/-- A fixed product of two Schwartz kernels, one per edge. -/
def PairKernel (φ : Family (Bool × Bool)) (ψ χ : 𝓢(Plane, ℂ)) : Prop :=
  ∀ z T, 0 < T → ∀ v, φ z T v =
    ψ (v (false,false), v (false,true)) * χ (v (true,false), v (true,true))

theorem pair_transverse : Transverse pairGraph pairForms := by
  intro e
  have he : edgeMap pairGraph pairForms e = LinearMap.id := by ext <;> rfl
  rw [he, LinearMap.det_id]
  exact one_ne_zero

private def pairEquiv : (Plane × Plane) ≃ᵐ ((Bool × Bool) → ℝ) where
  toFun x i := if i.1 then (if i.2 then x.2.2 else x.2.1) else
    (if i.2 then x.1.2 else x.1.1)
  invFun v := ((v (false,false), v (false,true)), (v (true,false), v (true,true)))
  left_inv := by intro x; rfl
  right_inv := by intro v; funext i; rcases i with ⟨a,b⟩; cases a <;> cases b <;> rfl
  measurable_toFun := by
    apply Measurable.of_eval
    rintro ⟨a,b⟩
    cases a <;> cases b <;> simp <;> fun_prop
  measurable_invFun := by
    change Measurable (fun v : Bool × Bool → ℝ ↦
      ((v (false,false), v (false,true)), (v (true,false), v (true,true))))
    fun_prop

/-- Area × area is the four-coordinate product measure, including the
normalization. This is proved on every measurable rectangle. -/
private theorem pair_preserving :
    MeasurePreserving pairEquiv (volume.prod volume) volume := by
  refine ⟨pairEquiv.measurable, (Measure.pi_eq (μ := fun _ : Bool × Bool ↦ (volume : Measure ℝ))
    (μ' := Measure.map pairEquiv (volume.prod volume)) ?_).symm⟩
  intro s _
  have hs : pairEquiv ⁻¹' (Set.univ.pi s) =
      (s (false,false) ×ˢ s (false,true)) ×ˢ (s (true,false) ×ˢ s (true,true)) := by
    ext x
    simp [pairEquiv, Bool.forall_bool, and_assoc]
  rw [MeasurableEquiv.map_apply, hs, Measure.prod_prod,
    Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Measure.prod_prod,
    Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
  ac_rfl

def pairData (f g : Plane → ℂ) : Bool → Plane → ℂ :=
  fun e ↦ if e then g else f

theorem wavelet_integrable_lp (g : Plane → ℂ) (ψ : 𝓢(Plane, ℂ))
    (hg : MemLp g 2 volume) (z : Plane) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : Plane ↦ g (z + T • v) * ψ v) volume := by
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hm : MemLp g 2 (Measure.map (fun v : Plane ↦ z + T • v) volume) := by
    change MemLp g 2 (Measure.map ((fun x : Plane ↦ z + x) ∘ (fun v : Plane ↦ T • v)) volume)
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_addHaar_smul volume hT.ne', Measure.map_smul _ (by fun_prop),
      map_add_left_eq_self]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact (hm.comp_of_map (by fun_prop)).integrable_mul (ψ.memLp 2 volume)

/-- Exact local identity, with integrability established before evaluating
the two Bochner integrals. -/
theorem pair_local_lp (φ : Family (Bool × Bool)) (g h : Plane → ℂ) (ψ χ : 𝓢(Plane, ℂ))
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hφ : PairKernel φ ψ χ) (z : Plane) {T : ℝ} (hT : 0 < T) :
    absIntegral volume (localForm pairGraph pairForms φ (pairData g h) z T) =
      ‖∫ v : Plane, g (z + T • v) * ψ v‖ₑ * ‖∫ v : Plane, h (z + T • v) * χ v‖ₑ := by
  rw [local_change _ _ _ _ _ hT]
  let f (v : Bool × Bool → ℝ) := graphProduct pairGraph (pairData g h)
    (coord pairForms T z v) * φ z T v
  let G (x : Plane) := g (z + T • x) * ψ x
  let H (x : Plane) := h (z + T • x) * χ x
  have he : f ∘ pairEquiv = (fun x : Plane × Plane ↦ G x.1 * H x.2) := by
    funext x
    simp only [Function.comp_apply, f, graphProduct, Fintype.prod_bool, hφ z T hT]
    change h (z + T • x.2) * g (z + T • x.1) * (ψ x.1 * χ x.2) =
      (g (z + T • x.1) * ψ x.1) * (h (z + T • x.2) * χ x.2)
    ac_rfl
  have hi : Integrable f volume := by
    apply (pair_preserving.integrable_comp_emb pairEquiv.measurableEmbedding).mp
    rw [he]
    exact (wavelet_integrable_lp g ψ hg z hT).mul_prod (wavelet_integrable_lp h χ hh z hT)
  change absIntegral volume f = _
  rw [absIntegral, ite_eq_left hi, ← pair_preserving.integral_comp' f]
  change ‖∫ x, (f ∘ pairEquiv) x ∂volume.prod volume‖ₑ = _
  rw [he, integral_prod_mul, enorm_mul]

/-- Global identity for the all-scale left side in Section 1. -/
theorem pair_cost_lp (φ : Family (Bool × Bool)) (g h : Plane → ℂ) (ψ χ : 𝓢(Plane, ℂ))
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hφ : PairKernel φ ψ χ) :
    continuousCost pairGraph pairForms φ (pairData g h) (Ioi 0) =
      ∫⁻ T in Ioi (0 : ℝ), (∫⁻ z : Plane, ‖∫ v : Plane, g (z + T • v) * ψ v‖ₑ *
        ‖∫ v : Plane, h (z + T • v) * χ v‖ₑ) * ENNReal.ofReal T⁻¹ := by
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro T hT
  simp only [scaleCost, pair_local_lp φ g h ψ χ hg hh hφ _ (show 0 < T from hT)]

/-- Exact local identity, with integrability established before evaluating
the two Bochner integrals. -/
theorem pair_local (φ : Family (Bool × Bool)) (g h ψ χ : 𝓢(Plane, ℂ))
    (hφ : PairKernel φ ψ χ) (z : Plane) {T : ℝ} (hT : 0 < T) :
    absIntegral volume (localForm pairGraph pairForms φ (pairInput g h) z T) =
      ‖∫ v : Plane, g (z + T • v) * ψ v‖ₑ * ‖∫ v : Plane, h (z + T • v) * χ v‖ₑ := by
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have he : pairInput g h = pairData g h := by ext e; cases e <;> rfl
  rw [he]
  exact pair_local_lp φ g h ψ χ (g.memLp 2 volume) (h.memLp 2 volume) hφ z hT

/-- Global identity for the all-scale left side in Section 1. -/
theorem pair_cost (φ : Family (Bool × Bool)) (g h ψ χ : 𝓢(Plane, ℂ))
    (hφ : PairKernel φ ψ χ) :
    continuousCost pairGraph pairForms φ (pairInput g h) (Ioi 0) =
      ∫⁻ T in Ioi (0 : ℝ), (∫⁻ z : Plane, ‖∫ v : Plane, g (z + T • v) * ψ v‖ₑ *
        ‖∫ v : Plane, h (z + T • v) * χ v‖ₑ) * ENNReal.ofReal T⁻¹ := by
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro T hT
  simp only [scaleCost, pair_local φ g h ψ χ hφ _ (show 0 < T from hT)]

private theorem projected_derivative (L : Plane × Plane →L[ℝ] Plane) (hL : ‖L‖ ≤ 1)
    (ψ : 𝓢(Plane, ℂ)) (k i : ℕ) (x : Plane × Plane) :
    ‖L x‖ ^ k * ‖iteratedFDeriv ℝ i (ψ ∘ L) x‖ ≤ SchwartzMap.seminorm ℝ k i ψ := by
  rw [L.iteratedFDeriv_comp_right (ψ.smooth ⊤) x (mod_cast le_top)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (ψ.le_seminorm ℝ k i (L x))
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hL))

/-- The product on the two planes is Schwartz. In each Leibniz term, charge
the entire polynomial weight to the coordinate with the larger norm. -/
private def schwartzProduct (ψ χ : 𝓢(Plane, ℂ)) : 𝓢(Plane × Plane, ℂ) where
  toFun x := ψ x.1 * χ x.2
  smooth' := ((ψ.smooth ⊤).comp contDiff_fst).mul ((χ.smooth ⊤).comp contDiff_snd)
  decay' := by
    intro k n
    let L := ContinuousLinearMap.fst ℝ Plane Plane
    let R := ContinuousLinearMap.snd ℝ Plane Plane
    let f := ψ ∘ L
    let g := χ ∘ R
    let A (j i : ℕ) := SchwartzMap.seminorm ℝ j i ψ
    let B (j i : ℕ) := SchwartzMap.seminorm ℝ j i χ
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
      (A k i * B 0 (n-i) + A 0 i * B k (n-i)), ?_⟩
    intro x
    have H := norm_iteratedFDeriv_mul_le ((ψ.smooth ⊤).comp L.contDiff)
      ((χ.smooth ⊤).comp R.contDiff) x (n := n) (mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left H (pow_nonneg (norm_nonneg x) k)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hf (j : ℕ) : ‖x.1‖ ^ j * ‖iteratedFDeriv ℝ i f x‖ ≤ A j i :=
      projected_derivative L (ContinuousLinearMap.norm_fst_le ..) ψ j i x
    have hg (j : ℕ) : ‖x.2‖ ^ j * ‖iteratedFDeriv ℝ (n-i) g x‖ ≤ B j (n-i) :=
      projected_derivative R (ContinuousLinearMap.norm_snd_le ..) χ j (n-i) x
    have hf₀ : ‖iteratedFDeriv ℝ i f x‖ ≤ A 0 i := by simpa using hf 0
    have hg₀ : ‖iteratedFDeriv ℝ (n-i) g x‖ ≤ B 0 (n-i) := by simpa using hg 0
    have hA (j : ℕ) : 0 ≤ A j i := (by positivity : 0 ≤ ‖x.1‖ ^ j *
      ‖iteratedFDeriv ℝ i f x‖).trans (hf j)
    have hB (j : ℕ) : 0 ≤ B j (n-i) := (by positivity : 0 ≤ ‖x.2‖ ^ j *
      ‖iteratedFDeriv ℝ (n-i) g x‖).trans (hg j)
    change ‖x‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (n-i) g x‖) ≤ _
    rw [Prod.norm_def]
    rcases le_total ‖x.1‖ ‖x.2‖ with hx|hx
    · rw [max_eq_right hx]
      apply le_trans (le_of_eq (show _ = (n.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i f x‖ * (‖x.2‖ ^ k * ‖iteratedFDeriv ℝ (n-i) g x‖))
        by ring))
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (mul_le_mul hf₀ (hg k) (by positivity) (hA 0)).trans
        (le_add_of_nonneg_left (mul_nonneg (hA k) (hB 0)))
    · rw [max_eq_left hx]
      apply le_trans (le_of_eq (show _ = (n.choose i : ℝ) *
          ((‖x.1‖ ^ k * ‖iteratedFDeriv ℝ i f x‖) * ‖iteratedFDeriv ℝ (n-i) g x‖)
        by ring))
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (mul_le_mul (hf k) hg₀ (norm_nonneg _) (hA k)).trans
        (le_add_of_nonneg_right (mul_nonneg (hA 0) (hB k)))

/-- Every pair of fixed Schwartz kernels defines a constant family of the
required product form. No cancellation is needed for this construction. -/
theorem exists_pairKernel (ψ χ : 𝓢(Plane, ℂ)) :
    ∃ K : 𝓢((Bool × Bool) → ℝ, ℂ), PairKernel (fun _ _ ↦ K) ψ χ := by
  let L : ((Bool × Bool) → ℝ) ≃ₗ[ℝ] Plane × Plane :=
    { pairEquiv.symm.toEquiv with
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L.toContinuousLinearEquiv
    (schwartzProduct ψ χ), fun _ _ _ _ ↦ rfl⟩

end Entangled
