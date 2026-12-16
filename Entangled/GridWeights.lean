module

public import Entangled.GridAtoms
public import Entangled.AtomWeights
public import Entangled.MaximalSegment

/-!
# The running maxima on the finite alphabet

A grid input is constant on each of its label fibres. Consequently every
running numerator, including the numerators at all ancestors, depends only
on the label of the fixed coordinate. This allows the analytic estimates
on the actual tree to be used with the finite local graph identities.
-/

@[expose] public noncomputable section
namespace Entangled.Grid

open MeasureTheory Set

variable {V E : Type} {q m : ℕ} [Fintype E]

def kernel (U : E → Fin (m+1) × Fin (m+1) → ℂ) (e : E) (z : Plane) : ℝ :=
  ‖U e (project m z)‖

def input (q : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ) (e : E)
    (z : (Fin q × Fin (m+1)) × (Fin q × Fin (m+1))) : ℂ :=
  U e (z.1.2,z.2.2)

def leftPoint (m : ℕ) (b : Fin (m+1)) : ℝ := (b.val:ℝ) / ((m:ℝ)+1)

variable (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ)

def wa (τ : ℝ) (t : Path V q) (x : Fin q × Fin (m+1)) : ℝ :=
  Maximal.W (kernel U e) (G.right e) τ t (leftPoint m x.2)

def wb (τ : ℝ) (t : Path V q) (x : Fin q × Fin (m+1)) : ℝ :=
  Maximal.W (kernel U e ∘ Prod.swap) (G.left e) τ t (leftPoint m x.2)

def normalizer (τ : ℝ) (t : Path V q) : ℝ :=
  Maximal.m (kernel U e) (G.left e) (G.right e) τ t

def μ (τ : ℝ) (t : Path V q) :=
  Atom.reweight G e (ν m t) (wa G e U τ t) (wb G e U τ t) (normalizer G e U τ t)

def changed (τ : ℝ) (t : Path V q) :=
  Atom.change G e (input q U) (wa G e U τ t) (wb G e U τ t) (normalizer G e U τ t)

variable {τ : ℝ}

theorem wa_pos (ht : 0 < τ) (t : Path V q) (x : Fin q × Fin (m+1)) :
    0 < wa G e U τ t x := Maximal.W_pos _ _ ht t _

theorem wb_pos (ht : 0 < τ) (t : Path V q) (x : Fin q × Fin (m+1)) :
    0 < wb G e U τ t x := Maximal.W_pos _ _ ht t _

theorem normalizer_pos (ht : 0 < τ) (t : Path V q) :
    0 < normalizer G e U τ t := Maximal.m_pos _ _ _ ht t

theorem μ_nonneg (ht : 0 < τ) (t : Path V q) (i : V) (x : Fin q × Fin (m+1)) :
    0 ≤ μ G e U τ t i x :=
  Atom.reweight_nonneg G e (ν m t) _ _ _ (ν_nonneg m t) (wa_pos G e U ht t)
    (wb_pos G e U ht t) (normalizer_pos G e U ht t) i x

theorem changed_other (τ : ℝ) (t : Path V q) (f : E) (hf : f ≠ e)
    (z : (Fin q × Fin (m+1)) × (Fin q × Fin (m+1))) :
    changed G e U τ t f z = input q U f z := Atom.change_other G e _ _ _ _ hf _

/-- Exact changed local form, for the weights constructed on the actual tree. -/
theorem form_changed [Fintype V] [DecidableEq V] (ht : 0 < τ)
    (σ : Path V q → V → Fin q → ℂ) (t : Path V q) :
    form G σ m U t = (normalizer G e U τ t : ℂ) *
      Atom.total G (μ G e U τ t) (fun i b => σ t i b.1) (changed G e U τ t) := by
  rw [form_eq_total]
  have h := Atom.total_reweight G e (ν m t) (fun i b => σ t i b.1) (input q U) _ _ _
    (wa_pos G e U ht t) (wb_pos G e U ht t) (normalizer_pos G e U ht t)
  convert h using 2 <;> congr 1

end Entangled.Grid
