module

public import Entangled.MoveStarGrid
public import Entangled.MoveTraceStar

/-!
# The A and Q variations of a moving product on the Gaussian grid

At each weight parameter close to zero we freeze the weights. The
centre derivative of the frozen mass has a cell multiplier independent
of that parameter. Simplicity of the graph identifies its occurrence in
a product column. This links the Gaussian derivatives to the measure
directions used in the weight estimate.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Motion Spectral Matrix Filter Finset
open scoped Topology

variable {V D I J : Type} [DecidableEq V] [Fintype V] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {r : V} {t τ δ : ℝ} {p : V → ℝ}

/-- The product matrix as a function of the mass array, with its weight
parameter held fixed. Concatenation preserves the two defining identities. -/
structure MovingTrace (R : ℝ → Reference V D) (t : ℝ) (p : V → ℝ) (r : V)
    (F : ℝ → (V → D → ℝ) → Matrix D I ℝ) (M : ℝ → Matrix D I ℝ)
    (a : D → ℝ) (b : V → I → ℝ) : Prop where
  row : ∀ s, (R s).Z t p r = a
  near : ∀ᶠ s in 𝓝 (0:ℝ), (R s).TraceBlock t p r (F s) b ∧ F s ((R s).mass t p) = M s

namespace MovingTrace
variable {R : ℝ → Reference V D} {F : ℝ → (V → D → ℝ) → Matrix D I ℝ}
    {M : ℝ → Matrix D I ℝ} {a : D → ℝ} {b : V → I → ℝ} (h : MovingTrace R t p r F M a b)
include h

omit [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem join {G : ℝ → (V → D → ℝ) → Matrix D J ℝ}
    {N : ℝ → Matrix D J ℝ} {c : V → J → ℝ} (g : MovingTrace R t p r G N a c) :
    MovingTrace R t p r (fun s X => (F s X).fromCols (G s X))
      (fun s => (M s).fromCols (N s)) a (fun i => Sum.elim (b i) (c i)) where
  row := h.row
  near := by
    filter_upwards [h.near, g.near] with s hs gs
    exact ⟨hs.1.join gs.1, by rw [hs.2, gs.2]⟩

theorem A_Q_row (hd : 0 < δ) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      (R s).A (fun X => potential δ (F s X)) t p r = logPair δ (M s)ᵀ (corr (M s)ᵀ a) ∧
      (R s).Q (fun X => potential δ (F s X)) t p r r =
        gramHessian δ (M s)ᵀ (corr (M s)ᵀ a) := by
  filter_upwards [h.near] with s hs
  simpa only [hs.2, h.row] using hs.1.A_Q_row hd

theorem A_Q_column (hd : 0 < δ) (i : V) (hi : i ≠ r) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      (R s).A (fun X => potential δ (F s X)) t p i = logPair δ (M s) (corr (M s) (b i)) ∧
      (R s).Q (fun X => potential δ (F s X)) t p i i =
        gramHessian δ (M s) (corr (M s) (b i)) := by
  filter_upwards [h.near] with s hs
  simpa only [hs.2] using hs.1.A_Q_column hd i hi

end MovingTrace

variable {m : ℕ} (n : ℕ) {α : V → ℝ} (p : V → ℝ)
    (ht : 0 < t) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (W : Weights V (Fin (m+2)) (fun l => enlargedMass n m t (p l)) τ)

/-- Freeze the weight density at parameter s in both the mass and its variations. -/
def frozenReference (s : ℝ) : Reference V (Fin (m+2)) where
  μ _ := cellMeasure n m
  le _ _ := MeasureTheory.Measure.restrict_le_self
  γ := W.γ s
  α := α
  pos j := zero_lt_one.trans_le (hα j).1

open Classical in
/-- The selected column, or none if the vertex is absent from the block. -/
def traceIndex (v : I → V) (i : V) : Option I :=
  if h : ∃ k, v k = i then some h.choose else none

omit [Fintype V] in
theorem pathAux_columnZ {v : I → V} (hv : Function.Injective v) (i : V) (s : ℝ) :
    (pathAux n m p ht hα v (traceIndex v i) W).z =
      (frozenReference n p hα W s).columnZ t p v i := by
  funext y
  unfold traceIndex Reference.columnZ
  split
  · rename_i h
    rw [pathAux_some, sum_eq_single h.choose, ite_eq_left h.choose_spec]
    · rfl
    · intro k _ hk
      rw [ite_eq_right (fun he => hk (hv (he.trans h.choose_spec.symm)))]
    · simp
  · rename_i h
    push Not at h
    simp [pathAux_none, h]

variable (r : V) (v : I → V) (q mark : Option I)
    (F : I → Fin (m+2) → Fin (m+2) → ℝ) (hf : ∀ j x y, |F j x y| ≤ 1)

def frozenBlock (s : ℝ) (X : V → Fin (m+2) → ℝ) :=
  massBlock (X r) (fun j => X (v j)) (W.starKernel (r := r) (i := v) mark F s)

theorem gridStar_trace (hn : 0 < n) (hv : Function.Injective v) (hr : ∀ k, v k ≠ r) :
    MovingTrace (frozenReference n p hα W) t p r (frozenBlock n p W r v mark F)
      (gridStar n p ht hα r v q mark F hf W).val
      (W.axis (gridSlice n m α p hα ht r true)).z
      (fun i => (pathAux n m p ht hα v (traceIndex v i) W).z) where
  row _ := rfl
  near := by
    have hw : ∀ᶠ s in 𝓝 (0:ℝ), ∀ k x, 0 < W.w s k x :=
      eventually_all.mpr fun k => eventually_all.mpr fun x =>
        (W.diffw k x).continuousAt.eventually (lt_mem_nhds (W.wpos k x))
    filter_upwards [W.diffM.continuousAt.eventually (lt_mem_nhds W.pos), hw] with s hm hp
    let R := frozenReference n p hα W s
    have mass (j x) : R.mass t p j x = varianceMass n m α t p j x * W.γ s j x :=
      mul_comm _ _
    have pos (j x) : 0 < R.mass t p j x := by
      rw [mass]
      exact mul_pos (varianceMass_pos n m hn hα ht p j x) (div_pos (hp j x) hm)
    constructor
    · rw [show (fun i => (pathAux n m p ht hα v (traceIndex v i) W).z) =
          R.columnZ t p v from funext fun i => pathAux_columnZ n p ht hα W hv i s]
      exact R.traceBlock_massBlock ht pos hv hr _
    · rw [gridStar_val _ _ _ _ _ _ _ _ _ _ _ _ hm hp]
      change frozenBlock n p W r v mark F s (R.mass t p) = _
      rw [frozenBlock, funext (mass r)]
      exact congrArg (fun f => massBlock _ f _) (funext fun j => funext (mass (v j)))

end Entangled.ContinuousGrid

namespace Entangled.ContinuousGrid.IncidentBlock
open Set Motion Spectral

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq I] [DecidableEq V]
    {G : Graph V E} {r : V} {m : ℕ} {t τ : ℝ} {α : V → ℝ}
    (A : IncidentBlock G r I) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (n : ℕ) (p : V → ℝ) (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (h : Regular n τ (shiftEnvelope U e) t (p (G.left e)) (p (G.right e)))
    (d : Velocity t) (q : Option I)

/-- Use the index traceIndex A.other i to select a column in the
weight bound. The matrix entries themselves are independent of q. -/
theorem moving_trace (hn : 0 < n) :
    let W := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
    MovingTrace (frozenReference n p hα W) t p r
      (frozenBlock n p W r A.other (A.mark e) (A.raw U))
      (A.moving e U n p ht hτ hU hα h d q).val
      (W.axis (gridSlice n m α p hα ht r true)).z
      (fun i => (pathAux n m p ht hα A.other (traceIndex A.other i) W).z) :=
  gridStar_trace n p ht hα _ r A.other q (A.mark e) (A.raw U) (A.raw_bound hU)
    hn A.other_injective A.other_ne_row

end Entangled.ContinuousGrid.IncidentBlock
