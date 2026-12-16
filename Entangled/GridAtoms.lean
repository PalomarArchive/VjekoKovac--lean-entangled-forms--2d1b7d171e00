module

public import Entangled.GridMass
public import Entangled.Atom

/-!
# One finite alphabet for all vertices at a box

An atom records a child digit and a finer grid cell. The two labels need
not be independent. Their respective marginals are uniform on the digits
and distributed according to the grid masses of the parent.
-/

@[expose] public noncomputable section
namespace Entangled.Grid

variable {V E : Type} {q : ℕ}

def ν (m : ℕ) (t : Path V q) (i : V) (b : Fin q × Fin (m+1)) : ℝ :=
  (q:ℝ)⁻¹ * mass m ((fun _ => b.1)::t) i b.2

theorem ν_nonneg (m : ℕ) (t : Path V q) (i : V) (b : Fin q × Fin (m+1)) :
    0 ≤ ν m t i b := mul_nonneg (by positivity) (mass_nonneg _ _ _ _)

theorem ν_digit (hq : 2 ≤ q) (m : ℕ) (t : Path V q) (i : V) (d : Fin q) :
    (∑ b, ν m t i (d,b)) = (q:ℝ)⁻¹ := by
  simp only [ν, ← Finset.mul_sum, mass_sum hq, mul_one]

theorem ν_label (hq : 2 ≤ q) (m : ℕ) (t : Path V q) (i : V) (b : Fin (m+1)) :
    (∑ d, ν m t i (d,b)) = mass m t i b := mass_refine hq m t i b

theorem ν_sum (hq : 2 ≤ q) (m : ℕ) (t : Path V q) (i : V) :
    ∑ b, ν m t i b = 1 := by
  rw [Fintype.sum_prod_type_right]
  simp_rw [ν_label hq, mass_sum hq]

theorem ν_cancel (hq : 2 ≤ q) (m : ℕ) {P : Set V} {σ : Path V q → V → Fin q → ℂ}
    (hs : Signs P σ) (t : Path V q) (i : V) (hi : i ∈ P) :
    (∑ b, (ν m t i b : ℂ) * σ t i b.1) = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum, ν_digit hq, ← Finset.mul_sum,
    hs.cancel t i hi, mul_zero]

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- Exact conversion of the local grid form into the product-measure
finite graph form. The alphabet includes zero-mass atoms. -/
theorem form_eq_total (G : Graph V E) (σ : Path V q → V → Fin q → ℂ)
    (m : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ) (t : Path V q) :
    form G σ m U t = Atom.total G (ν m t) (fun i b => σ t i b.1)
      (fun e z => U e (z.1.2,z.2.2)) := by
  let e := Equiv.arrowProdEquivProdArrow V (fun _ => Fin q) (fun _ => Fin (m+1))
  rw [form, Atom.total, ← e.symm.sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcard : Fintype.card (Digit V q) = q ^ Fintype.card V := by
    unfold Digit
    rw [Fintype.card_fun, Fintype.card_fin]
  have he (i : V) : ν m t i (e.symm (d,x) i) = (q:ℝ)⁻¹ * mass m (d::t) i (x i) := rfl
  simp only [he, hcard, Nat.cast_pow, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← inv_pow, Complex.ofReal_pow]
  dsimp only [e, Equiv.arrowProdEquivProdArrow]
  ac_rfl

end Entangled.Grid
