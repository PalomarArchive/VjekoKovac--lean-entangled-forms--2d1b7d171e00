module

public import Entangled.StarFactor

/-!
# A conditional tree at every point of the shared interval

At a fixed value of the common variable, the digit used for this variable
is prescribed. Conditioning the next-box law on that digit still gives a
uniform digit at every leaf. This file proves the exact identity between
the integral of the resulting conditional expectation and the weighted
average on the original tree, at arbitrary finite depth.
-/

@[expose] public noncomputable section
namespace Entangled.Star
open MeasureTheory Set PathDigits
open scoped ENNReal

variable {V : Type} {q : ℕ}

def region (i : V) (t : Path V q) (l : Fin q) : Set ℝ :=
  let v := base t i + (l.val:ℝ) * (width t / q)
  Ico v (v + width t / q)

open Classical in
/-- The extension outside the parent interval can use any digit. -/
def digit (hq : 2 ≤ q) (i : V) (t : Path V q) (x : ℝ) : Fin q :=
  if h : ∃ l, x ∈ region i t l then h.choose else ⟨0, by omega⟩

theorem digit_ae (hq : 2 ≤ q) (i : V) (t : Path V q) (l : Fin q) :
    ∀ᵐ x ∂child i t l, digit hq i t x = l := by
  have hm : ∀ᵐ x ∂child i t l, x ∈ region i t l :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_Ico)
  filter_upwards [hm] with x hx
  have h : ∃ k, x ∈ region i t k := ⟨l,hx⟩
  have he (k : Fin q) (hk : x ∈ region i t k) :
      digitFn (base t i) (width t) (fun d : Fin q => (d.val:ℂ)) x = (k.val:ℂ) :=
    digitFn_on_child _ (width_pos t hq) hq _ k hk
  unfold digit
  rw [dite_eq_left h]
  exact Fin.ext (Nat.cast_injective (R := ℂ) ((he _ h.choose_spec).symm.trans (he l hx)))

def pointLaw (hq : 2 ≤ q) (i : V) (w : Path V q → Digit V q → ℝ)
    (x : ℝ) (t : Path V q) : Digit V q → ℝ :=
  PathDigits.cond i (w t) (digit hq i t x)

variable [Fintype V] [DecidableEq V]

def inside (hq : 2 ≤ q) (i : V) (w : Path V q → Digit V q → ℝ)
    (f : Path V q → ℝ → ℝ) (n : ℕ) (t : Path V q) (x : ℝ) : ℝ :=
  level (pointLaw hq i w x) n t (fun s => f s x)

/-- A disintegration identity with an integrability guarantee. The only
assumptions on `f` are integrability on the corresponding parent intervals. -/
theorem disintegrate (hq : 2 ≤ q) (i : V) (w : Path V q → Digit V q → ℝ)
    (f : Path V q → ℝ → ℝ) (hf : ∀ t, Integrable (f t) (μ i t)) (n : ℕ) (t : Path V q) :
    Integrable (inside hq i w f n t) (μ i t) ∧
    (∫ x, inside hq i w f n t x ∂μ i t) =
      level w n t (fun s => ∫ x, f s x ∂μ i s) := by
  induction n generalizing t with
  | zero => exact ⟨hf t,rfl⟩
  | succ n ih =>
    let U (d : Digit V q) := inside hq i w f n (d :: t)
    have he (l : Fin q) : inside hq i w f (n+1) t =ᵐ[child i t l]
        (fun x => ∑ d, PathDigits.cond i (w t) l d * U d x) := by
      filter_upwards [digit_ae hq i t l] with x hx
      simp only [inside, level, pointLaw, hx, U]
    have hi (l : Fin q) (d : Digit V q) :
        Integrable (fun x => PathDigits.cond i (w t) l d * U d x) (child i t l) := by
      by_cases h : d i = l
      · subst l
        exact (ih (d :: t)).1.const_mul _
      · simp [PathDigits.cond, h]
    have hj : Integrable (inside hq i w f (n+1) t) (μ i t) := by
      rw [PathDigits.split hq i t, integrable_finsetSum_measure]
      exact fun l _ => ((integrable_finsetSum _ (fun d _ => hi l d)).congr (he l).symm).smul_measure
        ENNReal.ofReal_ne_top
    refine ⟨hj, ?_⟩
    rw [integrate hq i t _ hj, level]
    calc
      _ = ∑ l : Fin q, ∑ d, (q:ℝ)⁻¹ *
          (PathDigits.cond i (w t) l d * ∫ x, U d x ∂child i t l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_congr_ae (he l), integral_finsetSum _ (fun d _ => hi l d), smul_eq_mul,
          Finset.mul_sum]
        simp_rw [integral_const_mul]
      _ = _ := by
        have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_eq_single (d i)]
        · rw [← (ih (d :: t)).2]
          change _ = w t d * ∫ x, U d x ∂child i t (d i)
          simp only [PathDigits.cond, ite_true]
          field_simp
        · intro l _ hl
          simp [PathDigits.cond, Ne.symm hl]
        · simp

end Entangled.Star
