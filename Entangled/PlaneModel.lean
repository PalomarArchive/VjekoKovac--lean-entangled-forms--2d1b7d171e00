module

public import Entangled.PlaneHeat
public import Entangled.PlaneRegularTransport
public import Entangled.MoveScalarRegular
public import Entangled.WindowGraph

/-!
# Gaussian models on a graph

The joint smoothness condition is on independent positive masses and
weights, before the Lipschitz cone map is applied. Outside the star
only the displayed vanishing identities are required.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Motion Transport MeasureTheory Finset
open scoped ENNReal Topology

abbrev Functional (V : Type) (m : ℕ) :=
  WeightData V (Fin (m+2)) → (V → Fin (m+2) → ℝ) → ℝ

namespace WindowData

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    (r : V) (β : ℝ) {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (F : Functional V m)

def data := coneData n D.τ (shiftEnvelope D.U D.e) (G.left D.e) (G.right D.e)

def model : Model V (Fin (m+2)) where
  L := L
  r := r
  β := β
  field := (Reference.grid n m (fun _ _ => 1) α (fun i => zero_lt_one.trans_le (hα i).1)).field L r β
  R a := (D.data a).reference n α (fun i => zero_lt_one.trans_le (hα i).1)
  E a := F (D.data a)
  M a := (D.data a).1

/-- All input conditions involve finite dimensions at a single point.
No differentiation under a spatial integral is assumed here. -/
structure Admissible : Prop where
  smooth : ∀ (t : ℝ) (p : V → ℝ), 0 < t →
    ContDiffAt ℝ 2 (Function.uncurry F)
      (D.data (t,p), ((D.model r β hα F).R (t,p)).mass t p)
  nonneg : ∀ (t : ℝ) (p : V → ℝ), 0 < t → ∀ i, 0 ≤ (D.model r β hα F).Q (t,p) i i
  inactive : ∀ (t : ℝ) (p : V → ℝ), 0 < t → ∀ i, i ≠ r → ¬ Joined G r i →
    let T := D.model r β hα F
    T.P (t,p) i = 0 ∧ T.Q (t,p) r i = 0 ∧ T.Q (t,p) i i = 0

omit [Fintype V] in
theorem data_pos {t : ℝ} (ht : 0 < t) (p : V → ℝ) : 0 < (D.data (t,p)).1 :=
  D.cutoff.1.trans_le (normal_bounds n (Ioc_subset_Icc_self D.cutoff)
    (shiftEnvelope_bounds D.unit D.e) ht _ _).1

end WindowData
end Entangled.ContinuousGrid
