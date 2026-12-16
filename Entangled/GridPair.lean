module

public import Entangled.Grid
public import Entangled.GridWeights
public import Entangled.AtomPair

/-!
# Nonadjacent selected vertices, from rows to whole graphs

The row energy includes the absolute value of the distinguished kernel
when neither row meets it. No weight involving the other inputs is needed.
All measures are the actual finite marginals of the running weights.
-/

@[expose] public noncomputable section
namespace Entangled.Grid

open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q m : ℕ}
    (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    {τ : ℝ} {P : Set V} {σ : Path V q → V → Fin q → ℂ}

def rowCost (τ : ℝ) (σ : Path V q → V → Fin q → ℂ) (r s : V) (t : Path V q) : ℝ :=
  normalizer G e U τ t *
    Atom.energy G (μ G e U τ t) (fun i a => σ t i a.1) (changed G e U τ t) r s e

theorem form_pair (hq : 2 ≤ q) (ht : 0 < τ) (hs : Signs P σ)
    (hu : ∀ i x, ‖U i x‖ ≤ 1) (r s : V) (hne : r ≠ s) (h : ¬ Joined G r s)
    (t : Path V q) :
    ‖form G σ m U t‖ ≤ (1/2:ℝ) * (rowCost G e U τ σ r s t + rowCost G e U τ σ s r t) := by
  let : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hn := normalizer_pos G e U ht t
  have hc (f : E) (hf : f ≠ e) (x : (Fin q × Fin (m+1)) × (Fin q × Fin (m+1))) :
      ‖changed G e U τ t f x‖ ≤ 1 := by
    rw [changed_other G e U τ t f hf x]
    exact hu f _
  rw [form_changed G e U ht σ t, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn.le]
  refine (mul_le_mul_of_nonneg_left (Atom.pair_estimate G (μ G e U τ t)
    (fun i a => σ t i a.1) (changed G e U τ t) (μ_nonneg G e U ht t)
      (fun i a => hs.bound t i a.1) hne h e hc) hn.le).trans_eq ?_
  unfold rowCost
  ring

def sumCost (w : Path V q → Digit V q → ℝ) (N : ℕ) (g : Path V q → ℝ) :=
  ∑ n ∈ Finset.range N, level w n [] g

theorem nonadjacent (hq : 2 ≤ q) (ht : 0 < τ) (hs : Signs P σ)
    (hu : ∀ i x, ‖U i x‖ ≤ 1) (r s : V) (hne : r ≠ s) (h : ¬ Joined G r s)
    {w : Path V q → Digit V q → ℝ} (hw : Law G w) (N : ℕ) {B : ℝ}
    (hr : sumCost w N (rowCost G e U τ σ r s) ≤ B)
    (hs' : sumCost w N (rowCost G e U τ σ s r) ≤ B) :
    sumCost w N (fun t => ‖form G σ m U t‖) ≤ B := by
  unfold sumCost at *
  refine le_trans (b := ∑ n ∈ Finset.range N, level w n [] (fun t =>
    (1/2:ℝ) * (rowCost G e U τ σ r s t + rowCost G e U τ σ s r t))) ?_ ?_
  · exact sum_le_sum fun n _ => level_mono hw.nonneg n [] fun t _ =>
      form_pair G e U hq ht hs hu r s hne h t
  simp_rw [level_mul, level_add]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  linarith

end Entangled.Grid
