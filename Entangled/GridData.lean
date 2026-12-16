module

public import Entangled.GridPair

/-!
# The data of Section 2 for a finite dyadic test

The support areas determine the two distinguished indices and the lower
cutoff. In particular these choices are fixed across all boxes and levels.
-/

@[expose] public noncomputable section
namespace Entangled.Grid
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E} {q : ℕ}

def areas {m : ℕ} (S : E → Finset (Fin (m+1) × Fin (m+1))) (i : E) : ℝ :=
  (S i).card * (((m:ℝ)+1)⁻¹ ^ 2)

structure Data (G : Graph V E) (q : ℕ) where
  hq : 2 ≤ q
  P : Set V
  selected : Selected G P
  w : Path V q → Digit V q → ℝ
  law : Law G w
  σ : Path V q → V → Fin q → ℂ
  signs : Signs P σ
  real_signs : ∀ t i d, (σ t i d).im = 0
  N : ℕ
  k : ℕ
  depth : N ≤ k
  m : ℕ
  mesh : m = q^k - 1
  S : E → Finset (Fin (m+1) × Fin (m+1))
  nonempty : ∀ i, (S i).Nonempty
  U : E → Fin (m+1) × Fin (m+1) → ℂ
  unit : ∀ i x, ‖U i x‖ ≤ 1
  support : ∀ i x, x ∉ S i → U i x = 0
  real_input : ∀ i x, (U i x).im = 0
  e : E
  f : E
  least : ∀ i, areas S e ≤ areas S i
  greatest : ∀ i, areas S i ≤ areas S f

namespace Data
variable (D : Data G q)

def τ := areas D.S D.e / (2 * areas D.S D.f)
def H := Real.log (2 / D.τ)
def target (A C : ℝ) : ℝ := A * (areas D.S D.e * D.H ^ C)

theorem pos (i : E) : 0 < areas D.S i := by
  have := card_pos.mpr (D.nonempty i)
  unfold areas
  positivity

theorem τ_pos : 0 < D.τ :=
  div_pos (D.pos _) (mul_pos zero_lt_two (D.pos _))

theorem τ_le : D.τ ≤ 1/2 := by
  rw [τ, div_le_div_iff₀ (mul_pos zero_lt_two (D.pos _)) zero_lt_two]
  linarith [D.least D.f]

theorem target_eq [Nonempty E] (A C : ℝ) :
    D.target A C = A * restrictedCost C (areas D.S) := by
  have hmin : univ.inf' univ_nonempty (areas D.S) = areas D.S D.e :=
    le_antisymm (inf'_le _ (mem_univ _)) (le_inf' _ _ (fun i _ => D.least i))
  have hmax : univ.sup' univ_nonempty (areas D.S) = areas D.S D.f :=
    le_antisymm (sup'_le _ _ (fun i _ => D.greatest i)) (le_sup' _ (mem_univ _))
  have hr : 2 / D.τ = 4 * (areas D.S D.f / areas D.S D.e) := by
    rw [τ, div_div_eq_mul_div]
    ring
  simp only [target, H, hr, restrictedCost, hmin, hmax]

def row (r s : V) := sumCost D.w D.N (rowCost G D.e D.U D.τ D.σ r s)
def cost := sumCost D.w D.N (fun t => ‖form G D.σ D.m D.U t‖)

theorem via_pair (A C : ℝ) {r s : V} (hne : r ≠ s) (h : ¬ Joined G r s)
    (hr : D.row r s ≤ D.target A C) (hs : D.row s r ≤ D.target A C) :
    D.cost ≤ D.target A C :=
  nonadjacent G D.e D.U D.hq D.τ_pos D.signs D.unit r s hne h D.law D.N hr hs

end Data
end Entangled.Grid
