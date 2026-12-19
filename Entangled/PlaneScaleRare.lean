module

public import Entangled.PlaneScaleAreas
public import Entangled.PlaneScaleUniform

/-!
# Uniform separation cost for the distinguished row

The column comparison uses M = 4W, with W a bound for one ordered
coefficient. The resulting price of the auxiliary edge energies is
quadratic in 1 + β and at most linear in 1/λ. Combining this price
with the heat bound for one bounded edge gives the factor
(1 + β)⁴ n₀ H³ / λ in §6.2.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Real Finset

/-- Here n counts ordinary columns, q counts ordered pairs, d bounds the
vertex masses, and p bounds the product of all but one such mass. -/
def rareMixed (n q d p v x y : ℝ) :=
  (8 * (4 * (v * x))^2 * (n + 1) * y + 48 * (4 * (v * x)) * (2 * d^2) * q) * p^4 +
    16 * n * (4 * (1 + 2 * d^2))

theorem rareMixed_growth {n q d p v x y : ℝ}
    (hn : 0 ≤ n) (hq : 0 ≤ q) (hv : 0 ≤ v) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    rareMixed n q d p v x y ≤ rareMixed n q d p v 1 1 * x^2 * y := by
  have hx' : x ≤ x^2 * y := (show x ≤ x^2 by nlinarith).trans
    (le_mul_of_one_le_right (sq_nonneg _) hy)
  have he := mul_le_mul_of_nonneg_left hx' (show 0 ≤ 48 * (4 * v) * (2 * d^2) * q * p^4 by
    positivity)
  have hf := mul_le_mul_of_nonneg_left (hx.trans hx')
    (show 0 ≤ 16 * n * (4 * (1 + 2 * d^2)) by positivity)
  unfold rareMixed
  linarith only [he,hf]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {β l : ℝ}

/-- The exact coefficient before replacing the finite column set by
the whole graph. -/
def rareColumnCost (L : Forms V) (β l : ℝ) (s : Finset V) :=
  let N := 4 * (Reference.velocityCost L * (1 + β))
  (8 * N^2 * (s.card + 1) / l + 48 * N * (2 * (4^8)^2) * s.offDiag.card) *
    ((4^8)^(s.card-1))^4 + 16 * s.card * (4 * (1 + 2 * (4^8)^2))

def rareColumnCoeff (L : Forms V) :=
  rareMixed (Fintype.card V) (Fintype.card (V × V)) (4^8)
    ((4^8)^Fintype.card V) (Reference.velocityCost L) 1 1

theorem rareColumnCoeff_nonneg (L : Forms V) : 0 ≤ rareColumnCoeff L := by
  have hv := zero_le_one.trans (Reference.velocityCost_one L)
  unfold rareColumnCoeff rareMixed
  positivity

theorem rareColumnCost_le (L : Forms V) (hβ : 0 < β) (hl : 0 < l)
    (hlb : l * (4^8)^2 ≤ 1/4) (s : Finset V) :
    rareColumnCost L β l s ≤ rareColumnCoeff L * (1+β)^2 * l⁻¹ := by
  have hv := zero_le_one.trans (Reference.velocityCost_one L)
  have hx : 1 ≤ 1+β := le_add_of_nonneg_right hβ.le
  have hy : 1 ≤ l⁻¹ := one_le_inv₀ hl |>.mpr (by linarith)
  have hn : (s.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ s
  have hq : (s.offDiag.card : ℝ) ≤ Fintype.card (V × V) := by
    exact_mod_cast card_le_univ s.offDiag
  have hp : ((4:ℝ)^8)^(s.card-1) ≤ (4^8)^Fintype.card V :=
    pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans (card_le_univ s))
  unfold rareColumnCost rareColumnCoeff
  dsimp only
  rw [div_eq_mul_inv]
  refine le_trans ?_ (rareMixed_growth (Nat.cast_nonneg _) (Nat.cast_nonneg _) hv hx hy)
  unfold rareMixed
  gcongr

def rareRowCoeff (G : Graph V E) (L : Forms V) :=
  2 * (rareCoeff G L + rareColumnCoeff L / 2 *
    (26 * logCoeff G L + Fintype.card V * (26 * logCoeff G L)))

theorem rareRowCoeff_nonneg (G : Graph V E) (L : Forms V) : 0 ≤ rareRowCoeff G L := by
  have hm := rareCoeff_nonneg G L
  have hc := rareColumnCoeff_nonneg L
  have ha := logCoeff_nonneg G L
  unfold rareRowCoeff
  positivity

variable [Nonempty E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)

include hτ hm in
theorem rare_row_coeff_bound (hβ : 0 < β) (hl : 0 < l)
    (hlb : l * (4^8)^2 ≤ 1/4) (s : Finset V) :
    let M := rareCoeff G L * (1+β)^2 * restrictedCost 2 (areas n m S)
    let A := 2 * (logCoeff G L * (1+β)^2 * log (2/D.tailDelta) * restrictedCost 2 (areas n m S))
    2 * (M + rareColumnCost L β l s / 2 * (A + s.card * A)) ≤
      rareRowCoeff G L * (1+β)^4 * areas n m S D.e * D.H^3 * l⁻¹ := by
  dsimp only
  rw [D.cost_two_eq S hτ hm]
  have hH := D.H_ge_one S hτ
  have hx : 1 ≤ 1+β := le_add_of_nonneg_right hβ.le
  have hy : 1 ≤ l⁻¹ := one_le_inv₀ hl |>.mpr (by linarith)
  have hc := rareColumnCost_le L hβ hl hlb s
  have hp := rareColumnCoeff_nonneg L
  have hk := logCoeff_nonneg G L
  have hr := rareCoeff_nonneg G L
  have hn : (s.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ s
  have ha : 0 ≤ areas n m S D.e := by unfold areas; positivity
  have hδ := D.tailDelta_log hH
  have hd := zero_le_one.trans (row_log_one D.tailDelta_bounds.1 D.tailDelta_bounds.2)
  let A := 2 * (logCoeff G L * (1+β)^2 * (13 * D.H) * (areas n m S D.e * D.H^2))
  refine le_trans (b := 2 * (rareCoeff G L * (1+β)^4 * (areas n m S D.e * D.H^3) * l⁻¹ +
    rareColumnCoeff L * (1+β)^2 * l⁻¹ / 2 * (A + Fintype.card V * A))) ?_ ?_
  · refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two
    · refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hy)
      gcongr
      all_goals norm_num
    · unfold A
      gcongr
  · unfold rareRowCoeff A
    exact le_of_eq (by ring)

end Entangled.ContinuousGrid.WindowData
