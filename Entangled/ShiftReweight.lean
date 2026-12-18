module

public import Entangled.ShiftCone
public import Entangled.AtomWeights
public import Entangled.AtomTriangleExterior

/-!
# Reweighting the shifted finite form at the distinguished edge

The exact change of measure from §2.2 uses arbitrary positive weights.
The Schur and size bounds are then checked with a common constant B,
allowing for the larger reference density from §6.1.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} {m : ℕ}

/-- The vertex measures before the change at the two endpoints. -/
def shiftReference (n m : ℕ) (t : ℝ) (p : V → ℝ) (i : V) :=
  shiftMass n m t (p i)

/-- The edge arrays extended by zero on the exterior label. -/
def shiftInput (U : E → Fin (m+1) × Fin (m+1) → ℂ) (e : E)
    (x : Fin (m+2) × Fin (m+2)) : ℂ :=
  pad m (U e) x.1 x.2

theorem shiftInput_bound {U : E → Fin (m+1) × Fin (m+1) → ℂ}
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (e : E) (x : Fin (m+2) × Fin (m+2)) :
    ‖shiftInput U e x‖ ≤ 1 := by
  rcases x with ⟨a,b⟩
  cases a using Fin.cases with
  | zero => simp [shiftInput, pad]
  | succ a =>
    cases b using Fin.cases with
    | zero => simp [shiftInput, pad]
    | succ b => simpa [shiftInput, pad] using hU e (a,b)

theorem shiftInput_real {U : E → Fin (m+1) × Fin (m+1) → ℂ}
    (hU : ∀ i x, (U i x).im = 0) (e : E) (x : Fin (m+2) × Fin (m+2)) :
    (shiftInput U e x).im = 0 := by
  rcases x with ⟨a,b⟩
  cases a using Fin.cases <;> cases b using Fin.cases <;> simp [shiftInput, pad, hU]

variable [Fintype E]

/-- At fixed parameters, the identity for the complex contraction requires
only positivity of the weights and normalizer. -/
theorem unitShiftTable_reweight [Fintype V] [DecidableEq V]
    (G : Graph V E) (e : E) (P : Set V) (L : Forms V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ) (t : ℝ) (y : V → ℝ) (z : Plane)
    (wa wb : Fin (m+2) → ℝ) (M : ℝ)
    (ha : ∀ a, 0 < wa a) (hb : ∀ b, 0 < wb b) (hM : 0 < M) :
    let p := center L z + y
    unitShiftTable n m G P L U t y z =
      (M : ℂ) * Atom.total G
        (Atom.reweight G e (shiftReference n m t p) wa wb M)
        (fun i a => (unitShiftMask n m P t (p i) i a : ℂ))
        (Atom.change G e (shiftInput U) wa wb M) :=
  Atom.total_reweight G e (shiftReference n m t (center L z + y))
    (fun i a => (unitShiftMask n m P t ((center L z + y) i) i a : ℂ))
    (shiftInput U) wa wb M ha hb hM

/-- The two marginal and two mean inequalities from §2.2. The normalizer
and both endpoint functions can depend on the centre, scale and shift. -/
structure ShiftWeights (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (n : ℕ) (t : ℝ) (p : V → ℝ) (τ B : ℝ) where
  left : Fin (m+2) → ℝ
  right : Fin (m+2) → ℝ
  mass : ℝ
  cutoff : 0 < τ
  one : 1 ≤ B
  left_min : ∀ a, τ/2 ≤ left a
  right_min : ∀ b, τ/2 ≤ right b
  mass_min : τ ≤ mass
  mass_max : mass ≤ 1
  left_avg : (∑ a, shiftMass n m t (p (G.left e)) a * left a) ≤ B * mass
  right_avg : (∑ b, shiftMass n m t (p (G.right e)) b * right b) ≤ B * mass
  row : ∀ a, (∑ b, shiftMass n m t (p (G.right e)) b * ‖shiftInput U e (a,b)‖) ≤ B * left a
  col : ∀ b, (∑ a, shiftMass n m t (p (G.left e)) a * ‖shiftInput U e (a,b)‖) ≤ B * right b

namespace ShiftWeights

variable {G : Graph V E} {e : E} {U : E → Fin (m+1) × Fin (m+1) → ℂ}
    {n : ℕ} {t : ℝ} {p : V → ℝ} {τ B K : ℝ}
    (W : ShiftWeights G e U n t p τ B)

theorem left_pos (a : Fin (m+2)) : 0 < W.left a :=
  (half_pos W.cutoff).trans_le (W.left_min a)

theorem right_pos (b : Fin (m+2)) : 0 < W.right b :=
  (half_pos W.cutoff).trans_le (W.right_min b)

theorem mass_pos : 0 < W.mass := W.cutoff.trans_le W.mass_min

def μ := Atom.reweight G e (shiftReference n m t p) W.left W.right W.mass

def F := Atom.change G e (shiftInput U) W.left W.right W.mass

theorem nonneg (ht : 0 < t) (i : V) (a : Fin (m+2)) : 0 ≤ W.μ i a :=
  Atom.reweight_nonneg G e _ _ _ _ (fun i => shiftMass_nonneg n m ht (p i))
    W.left_pos W.right_pos W.mass_pos i a

theorem total_mass (ht : 0 < t) (i : V) : ∑ a, W.μ i a ≤ B :=
  Atom.mass_reweight G e _ _ _ _ W.mass_pos
    (fun i => (shiftMass_sum n m ht (p i)).trans_le W.one) W.left_avg W.right_avg i

theorem row_bound (a : Fin (m+2)) :
    (∑ b, ‖W.F e (a,b)‖ * W.μ (G.right e) b) ≤ B :=
  Atom.schur_row G e _ _ _ _ _ W.left_pos W.right_pos W.mass_pos
    (fun x => by simpa only [shiftReference, mul_comm (‖_‖)] using W.row x) a

theorem col_bound (b : Fin (m+2)) :
    (∑ a, ‖W.F e (a,b)‖ * W.μ (G.left e) a) ≤ B :=
  Atom.schur_col G e _ _ _ _ _ W.left_pos W.right_pos W.mass_pos
    (fun y => by simpa only [shiftReference, mul_comm (‖_‖)] using W.col y) b

theorem F_real (hreal : ∀ i x, (U i x).im = 0) (f : E) (a : Fin (m+2) × Fin (m+2)) :
    ((W.F f a).re : ℂ) = W.F f a := by
  have him : (W.F f a).im = 0 := by
    unfold F Atom.change
    split <;> simp only [Complex.mul_im, Complex.ofReal_im, shiftInput_real hreal,
      Complex.one_im, mul_zero, zero_mul, zero_add]
  simpa [him] using Complex.re_add_im (W.F f a)

/-- The normalized real matrix on the distinguished edge satisfies
Schur's test in either orientation, including zero-mass cells. -/
theorem matrix_schur (ht : 0 < t) :
    Modes.Schur (Atom.matrixOf (W.μ (G.left e)) (W.μ (G.right e))
      (fun a b => (W.F e (a,b)).re)) B := by
  refine Atom.matrix_schur _ _ (W.nonneg ht _) (W.nonneg ht _) _
    (zero_le_one.trans W.one) ?_ ?_
  · intro a
    refine le_trans ?_ (W.row_bound a)
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (W.nonneg ht _ _)
  · intro b
    refine le_trans ?_ (W.col_bound b)
    exact Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (W.nonneg ht _ _)

/-- The input at the distinguished edge is still unscaled in this form.
Only the auxiliary bounded-kernel tests divide the input by K. -/
def toLocal (P : Set V) (ht : 0 < t) (hU : ∀ i x, ‖U i x‖ ≤ 1) (hK : 4/τ^2 ≤ K) :
    Atom.Triangle.Local G e (Fin (m+2)) K B where
  μ := W.μ
  σ := fun i a => unitShiftMask n m P t (p i) i a
  F := fun j x => (W.F j x).re
  size := by
    have hu := W.mass_min.trans W.mass_max
    have hτ := W.cutoff
    refine le_trans ?_ hK
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  one := W.one
  nonneg := W.nonneg ht
  mass := W.total_mass ht
  mult := fun i => unitShiftMask_bound n m P ht (p i) i
  other := by
    intro f hf x
    rw [F, Atom.change_other _ _ _ _ _ _ hf]
    exact (Complex.abs_re_le_norm _).trans (shiftInput_bound hU f x)
  upper := by
    rintro ⟨a,b⟩
    exact (Complex.abs_re_le_norm _).trans ((Atom.change_bound G e (shiftInput U) _ _ _
      W.cutoff W.left_min W.right_min W.mass_pos W.mass_max (shiftInput_bound hU e) a b).trans hK)
  row := by
    intro a
    refine le_trans ?_ (W.row_bound a)
    exact Finset.sum_le_sum fun b _ => (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (W.nonneg ht _ _))
  col := by
    intro b
    refine le_trans ?_ (W.col_bound b)
    exact Finset.sum_le_sum fun a _ => (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (W.nonneg ht _ _))

/-- The real contraction in the graph lemmas is exactly the original
complex unit-mask contraction, up to the single outer normalizer. -/
theorem unit_eq [Fintype V] [DecidableEq V] {L : Forms V} {y : V → ℝ} {z : Plane}
    (W : ShiftWeights G e U n t (center L z + y) τ B)
    (P : Set V) (ht : 0 < t) (hU : ∀ i x, ‖U i x‖ ≤ 1) (hK : 4/τ^2 ≤ K)
    (hreal : ∀ i x, (U i x).im = 0) :
    unitShiftTable n m G P L U t y z =
      ((W.mass * (W.toLocal P ht hU hK).value : ℝ) : ℂ) := by
  rw [unitShiftTable_reweight G e P L U n t y z W.left W.right W.mass
    W.left_pos W.right_pos W.mass_pos, Complex.ofReal_mul,
    ← (W.toLocal P ht hU hK).value_complex]
  simp only [toLocal, W.F_real hreal]
  rfl

end ShiftWeights

/-- The nonnegative table that determines the weights. -/
def shiftEnvelope (U : E → Fin (m+1) × Fin (m+1) → ℂ) (e : E)
    (a b : Fin (m+2)) : ℝ := ‖shiftInput U e (a,b)‖

omit [Fintype E] in
theorem shiftEnvelope_bounds {U : E → Fin (m+1) × Fin (m+1) → ℂ}
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (e : E) (a b : Fin (m+2)) :
    shiftEnvelope U e a b ∈ Icc (0:ℝ) 1 :=
  ⟨norm_nonneg _, shiftInput_bound hU e (a,b)⟩

/-- The actual §6.1 cone suprema satisfy all local weight requirements
for the variance-2t² Gaussian cells. The constant 4⁸ is the uniform
comparison factor from the enlarged density bound. -/
def coneWeights (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (n : ℕ) {t : ℝ} (p : V → ℝ) {τ : ℝ} (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) : ShiftWeights G e U n t p τ (4^8) :=
  let u := shiftEnvelope U e
  let a := p (G.left e)
  let b := p (G.right e)
  have hc : τ ∈ Icc (0:ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have hu : ∀ i j, u i j ∈ Icc (0:ℝ) 1 := shiftEnvelope_bounds hU e
  have hv : ∀ i j, Function.swap u i j ∈ Icc (0:ℝ) 1 := fun i j => hu j i
  have hp := reference_bounds n hc hu ht a b (by positivity : 0 ≤ (4:ℝ)^8)
    (shiftMass n m t a) (shiftMass_le_enlargedMass n m ht a)
  have hq := reference_bounds_right n hc hu ht a b (by positivity : 0 ≤ (4:ℝ)^8)
    (shiftMass n m t b) (shiftMass_le_enlargedMass n m ht b)
  { left := fun i => endpoint n τ u i t b
    right := fun j => endpoint n τ (Function.swap u) j t a
    mass := normal n τ u t a b
    cutoff := hτ.1
    one := by norm_num
    left_min := fun i => (endpoint_bounds n hc hu i ht b).1
    right_min := fun j => (endpoint_bounds n hc hv j ht a).1
    mass_min := (normal_bounds n hc hu ht a b).1
    mass_max := (normal_bounds n hc hu ht a b).2
    left_avg := hp.1
    right_avg := hq.1
    row := hq.2
    col := hp.2 }

/-- Absolute-value version for the outer nonnegative integral. The
normalizer remains outside the real contraction. -/
theorem unitShiftTable_cone [Fintype V] [DecidableEq V]
    (G : Graph V E) (e : E) (P : Set V) (L : Forms V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ) {t : ℝ} (y : V → ℝ) (z : Plane)
    {τ K : ℝ} (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hK : 4/τ^2 ≤ K)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (hreal : ∀ i x, (U i x).im = 0) :
    let W := coneWeights G e U n (center L z + y) ht hτ hU
    ‖unitShiftTable n m G P L U t y z‖ₑ =
      ENNReal.ofReal W.mass * ‖(W.toLocal P ht hU hK).value‖ₑ := by
  intro W
  rw [W.unit_eq P ht hU hK hreal, ← ofReal_norm, Complex.norm_real, norm_mul,
    Real.norm_of_nonneg W.mass_pos.le, ENNReal.ofReal_mul W.mass_pos.le, ofReal_norm]

end Entangled.ContinuousGrid

