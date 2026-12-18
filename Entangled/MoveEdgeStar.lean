module

public import Entangled.MoveEdgeWindow
public import Entangled.MoveLogSize

/-!
# One- and two-block trace–log endpoints in §4.3

Each block has a common row vertex and an arbitrary nonempty family of
incident edges. The row can appear on either side of the stored edge.
We charge one edge per block, uniformly in the choice of edge, the size
of the grid and the reference variances. There is one extra factor
`log (2 / δ)` over the Hilbert–Schmidt endpoint.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Finset
open scoped ENNReal

variable {V E I J : Type} [Fintype E] {G : Graph V E} {r : V}
    {n m : ℕ} {t τ δ : ℝ} {e : E} {p α : V → ℝ}
    {U : E → Fin (m+1) × Fin (m+1) → ℂ}

/-- An indexed family of distinct incident edges with row vertex `r`. -/
structure IncidentBlock (G : Graph V E) (r : V) (I : Type) where
  edge : I ↪ E
  incident : ∀ i, G.left (edge i) = r ∨ G.right (edge i) = r

/-- A common bound for the energy of any block. -/
def starCoeff (_G : Graph V E) : ℝ := ((4:ℝ)^8)^(Fintype.card E+1)

theorem starCoeff_pos (G : Graph V E) : 0 < starCoeff G := by
  unfold starCoeff
  positivity

def starLog (G : Graph V E) (δ : ℝ) : ℝ :=
  (3+2*(1+(starCoeff G + starCoeff G))^2) * Real.log (2/δ) * starCoeff G

theorem starLog_nonneg (G : Graph V E) (hd : 0 < δ) (hd' : δ ≤ 1/2) : 0 ≤ starLog G δ := by
  have hl := Real.log_nonneg ((one_le_div hd).mpr (show δ ≤ 2 by linarith))
  have hs := starCoeff_pos G
  unfold starLog
  positivity

namespace IncidentBlock

variable (A : IncidentBlock G r I) {B : ℝ} (W : ShiftWeights G e U n t p τ B)

open Classical in
def other (i : I) := if G.left (A.edge i) = r then G.right (A.edge i) else G.left (A.edge i)

open Classical in
def kernel (K : ℝ) (i : I) : Fin (m+2) → Fin (m+2) → ℝ :=
  if G.left (A.edge i) = r then W.boundedAt K (A.edge i)
  else Function.swap (W.boundedAt K (A.edge i))

theorem kernel_bound {K : ℝ} (hK : 4/τ^2 ≤ K) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (i : I) (x y : Fin (m+2)) : |A.kernel W K i x y| ≤ 1 := by
  unfold kernel
  split
  · exact (W.boundedAt_le hK _ _ _).trans (shiftInput_bound hU _ _)
  · exact (W.boundedAt_le hK _ _ _).trans (shiftInput_bound hU _ _)

theorem oriented_energy (α : V → ℝ) (K : ℝ) (i : I) :
    Spectral.energy (Atom.matrixOf (W.massAt α r) (W.massAt α (A.other i)) (A.kernel W K i)) =
      W.edgeHS α (A.edge i) (W.boundedAt K (A.edge i)) := by
  unfold other kernel ShiftWeights.edgeHS
  split
  · rename_i h
    rw [h]
  · rename_i h
    rw [(A.incident i).resolve_left h, ← Spectral.energy_transpose]
    congr 1
    ext x y
    simp only [Matrix.transpose_apply, Atom.matrixOf, Matrix.of_apply, Function.swap]
    ring

variable [Fintype I] [DecidableEq I]

/-- Row and column factors include the square roots of the actual
reweighted masses in the normalized cell basis. -/
def op (α : V → ℝ) (K : ℝ) :=
  Spectral.massBlock (W.massAt α r) (fun i => W.massAt α (A.other i)) (A.kernel W K)

theorem energy_le (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t)
    (hc : ∀ i, ∑ x, W.massAt α i x ≤ 4^8) {K : ℝ} (hK : 4/τ^2 ≤ K)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) : Spectral.energy (A.op W α K) ≤ starCoeff G := by
  have hm := W.massAt_nonneg hα ht
  have hi := Fintype.card_le_of_injective A.edge A.edge.injective
  exact (Spectral.massBlock_size (hm r) (fun i => hm (A.other i)) (by positivity)
    (hc r) (fun i => hc (A.other i)) (A.kernel_bound W hK hU)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hi 1))

theorem energy_edge (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t)
    (hc : ∀ i, ∑ x, W.massAt α i x ≤ 4^8) {K : ℝ} (hK : 4/τ^2 ≤ K)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (i : I) :
    Spectral.energy (A.op W α K) ≤
      starCoeff G * W.edgeHS α (A.edge i) (W.boundedAt K (A.edge i)) := by
  have hm := W.massAt_nonneg hα ht
  have hi := Fintype.card_le_of_injective A.edge A.edge.injective
  rw [← A.oriented_energy W α K i]
  exact (Spectral.massBlock_edge (hm r) (fun i => hm (A.other i))
    (fun i => hc (A.other i)) (A.kernel_bound W hK hU) i).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (show Fintype.card I - 1 ≤ Fintype.card E + 1 by omega)) (Spectral.energy_nonneg _))

theorem potential_edge (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t)
    (hc : ∀ i, ∑ x, W.massAt α i x ≤ 4^8) {K : ℝ} (hK : 4/τ^2 ≤ K)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/2) (i : I) :
    |Spectral.potential δ (A.op W α K)| ≤
      starLog G δ * W.edgeHS α (A.edge i) (W.boundedAt K (A.edge i)) := by
  have h := (A.energy_le W hα ht hc hK hU).trans
    (le_add_of_nonneg_right (starCoeff_pos G).le)
  exact (Spectral.potential_budget hd hd' _ h (A.energy_edge W hα ht hc hK hU i)).trans_eq
    (mul_assoc _ _ _).symm

theorem join_edge [Fintype J] [DecidableEq J] (C : IncidentBlock G r J)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (ht : 0 < t)
    (hc : ∀ i, ∑ x, W.massAt α i x ≤ 4^8) {K : ℝ} (hK : 4/τ^2 ≤ K)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/2) (i : I) (j : J) :
    |Spectral.potential δ ((A.op W α K).fromCols (C.op W α K))| ≤
      starLog G δ * (W.edgeHS α (A.edge i) (W.boundedAt K (A.edge i)) +
        W.edgeHS α (C.edge j) (W.boundedAt K (C.edge j))) := by
  have h := add_le_add (A.energy_le W hα ht hc hK hU) (C.energy_le W hα ht hc hK hU)
  have he := add_le_add (A.energy_edge W hα ht hc hK hU i) (C.energy_edge W hα ht hc hK hU j)
  rw [← mul_add] at he
  have heq := Spectral.energy_cols ((A.op W α K).fromCols (C.op W α K))
  exact (Spectral.potential_budget hd hd' _ (heq.trans_le h) (heq.trans_le he)).trans_eq
    (mul_assoc _ _ _).symm

end IncidentBlock

namespace WindowData

variable {L : Forms V} {P : Set V} (D : WindowData G P L n m)

private theorem edge_measurable_aux (ht : 0 < t) (y α : V → ℝ)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (W : ∀ z, ShiftWeights G D.e D.U n t (center L z + y) D.τ (4^8))
    (hm : Measurable (fun z => (W z).mass))
    (hl : ∀ x, Measurable (fun z => (W z).left x))
    (hr : ∀ x, Measurable (fun z => (W z).right x)) :
    Measurable (fun z => (W z).mass) ∧
    (∀ i x, Measurable (fun z => (W z).massAt α i x)) ∧
    (∀ f x b, Measurable (fun z => (W z).boundedAt D.K f x b)) := by
  have hp (i : V) : Continuous (fun z => (center L z + y) i) :=
    (L i).continuous_of_finiteDimensional.add continuous_const
  have hμ (i x) : Measurable (fun z => (W z).massAt α i x) := by
    have ha := zero_lt_one.trans_le (hα i).1
    have hg : Continuous (fun z => varianceMass n m α t (center L z + y) i x) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      exact gaussianCell_continuousAt (μ := cellMeasure n m x)
        (s := fun _ => α i * t^2) Measure.restrict_le_self continuousAt_const
        (hp i).continuousAt (by positivity)
    simp only [ShiftWeights.massAt, Atom.reweight]
    refine (hg.measurable.mul ?_).mul ?_
    · by_cases h : i = G.left D.e
      · simp only [h, ite_true]
        exact (hl x).div hm
      · simp only [ite_eq_right h]
        exact measurable_const
    · by_cases h : i = G.right D.e
      · simp only [h, ite_true]
        exact (hr x).div hm
      · simp only [ite_eq_right h]
        exact measurable_const
  have hk (f x b) : Measurable (fun z => (W z).boundedAt D.K f x b) := by
    by_cases h : f = D.e
    · simp only [ShiftWeights.boundedAt, ShiftWeights.F, Atom.change, ite_eq_left h,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact (measurable_const.mul (hm.div ((hl x).mul (hr b)))).div_const _
    · simp only [ShiftWeights.boundedAt, ShiftWeights.F, Atom.change, ite_eq_right h]
      exact measurable_const
  exact ⟨hm,hμ,hk⟩

/-- All edge and mass entries are measurable functions of the centre. -/
theorem edge_components_measurable (ht : 0 < t) (y α : V → ℝ)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) :
    let W z := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
    Measurable (fun z => (W z).mass) ∧
      (∀ i x, Measurable (fun z => (W z).massAt α i x)) ∧
      (∀ f x b, Measurable (fun z => (W z).boundedAt D.K f x b)) := by
  intro W
  have hp (i : V) : Continuous (fun z => (center L z + y) i) :=
    (L i).continuous_of_finiteDimensional.add continuous_const
  have hu := shiftEnvelope_bounds D.unit D.e
  have hv : ∀ i j, Function.swap (shiftEnvelope D.U D.e) i j ∈ Icc (0:ℝ) 1 :=
    fun i j => hu j i
  have hm :=
    (normal_measurable n D.cutoff hu ht).comp
      ((hp (G.left D.e)).measurable.prodMk (hp (G.right D.e)).measurable)
  have hl (x) :=
    (endpoint_measurable n D.cutoff hu ht x).comp (hp (G.right D.e)).measurable
  have hr (x) :=
    (endpoint_measurable n D.cutoff hv ht x).comp (hp (G.left D.e)).measurable

  exact D.edge_measurable_aux ht y α hα W hm hl hr

/-- The edge majorant is measurable, so two independently charged
edges can be added inside a lower integral over the centre plane. -/
theorem bounded_edge_measurable (f : E) (ht : 0 < t) (y α : V → ℝ)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) :
    Measurable (fun z =>
      let W := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
      ENNReal.ofReal (W.mass * W.edgeHS α f (W.boundedAt D.K f))) := by
  let W z := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
  obtain ⟨hm,hμ,hk⟩ := D.edge_components_measurable ht y α hα
  change Measurable (fun z => ENNReal.ofReal ((W z).mass *
    (W z).edgeHS α f ((W z).boundedAt D.K f)))
  have he (z) := (W z).edgeHS_eq hα ht f ((W z).boundedAt D.K f)
  simp_rw [he]
  apply Measurable.ennreal_ofReal
  refine hm.mul (Finset.measurable_fun_sum _ fun x _ => ?_)
  refine (hμ _ x).mul (Finset.measurable_fun_sum _ fun b _ => ?_)
  exact (hμ _ b).mul ((hk f x b).pow_const _)

variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i) (hn : 0 < n)
    (hS : ∀ i x, x ∉ S i → D.U i x = 0) (hL : Transverse G L)
    (ht : 0 < t) (y α : V → ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (hd : 0 < δ) (hd' : δ ≤ 1/2)

include hτ hm hn hS hL hα hd hd'

variable [Fintype I] [DecidableEq I] (A : IncidentBlock G r I)

/-- Any nonempty incident block, with a choice of one edge to charge. -/
theorem star_endpoint (i : I) :
    (∫⁻ z, let W := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
           ENNReal.ofReal (W.mass * |Spectral.potential δ (A.op W α D.K)|)) ≤
      ENNReal.ofReal (starLog G δ) *
        (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S))) := by
  refine le_trans ?_ (mul_le_mul_right (D.bounded_edge S hτ hm hn hS hL (A.edge i) ht y α hα) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  let W := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
  have hc := cone_massAt_total G D.e D.U n (center L z + y) ht D.cutoff D.unit hα
  have h := A.potential_edge W hα ht hc (le_refl D.K) D.unit hd hd' i
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h W.mass_pos.le)).trans_eq ?_
  rw [mul_left_comm W.mass, ENNReal.ofReal_mul (starLog_nonneg G hd hd')]

/-- Two blocks sharing the same row, with the same uniform constant per block. -/
theorem join_endpoint [Fintype J] [DecidableEq J] (C : IncidentBlock G r J) (i : I) (j : J) :
    (∫⁻ z, let W := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
           ENNReal.ofReal (W.mass *
             |Spectral.potential δ ((A.op W α D.K).fromCols (C.op W α D.K))|)) ≤
      ENNReal.ofReal (starLog G δ) *
        (2 * (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)))) := by
  have h₁ := D.bounded_edge S hτ hm hn hS hL (A.edge i) ht y α hα
  have h₂ := D.bounded_edge S hτ hm hn hS hL (C.edge j) ht y α hα
  rw [two_mul]
  refine le_trans ?_ (mul_le_mul_right (add_le_add h₁ h₂) _)
  rw [← lintegral_add_left (D.bounded_edge_measurable (A.edge i) ht y α hα),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  let W := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
  have hc := cone_massAt_total G D.e D.U n (center L z + y) ht D.cutoff D.unit hα
  have h := A.join_edge W C hα ht hc (le_refl D.K) D.unit hd hd' i j
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h W.mass_pos.le)).trans ?_
  rw [mul_left_comm W.mass, ENNReal.ofReal_mul (starLog_nonneg G hd hd'), mul_add W.mass]
  exact mul_le_mul_right ENNReal.ofReal_add_le _

end WindowData
end Entangled.ContinuousGrid
