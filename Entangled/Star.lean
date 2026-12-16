module

public import Entangled.StarDisintegrate
public import Entangled.ScalarProductWeight
public import Entangled.Orientation

/-!
# Theorem 1 for arbitrary finite stars

The cancellation condition guarantees two selected leaves. The conditional
tree at every fixed value of the shared coordinate has a uniform digit on
each leaf. A common distinguished edge and a common cutoff are chosen for
all these trees. This choice avoids any loss from small cross-sections
of the supports. The general interpolation theorem then applies.
-/

@[expose] public noncomputable section
namespace Entangled
open MeasureTheory Finset PathDigits

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

namespace Star

omit [Fintype V] [DecidableEq V] in
theorem selected_elsewhere (G : Graph V E) (i : V) (hi : ∀ e, G.left e = i)
    (P : Set V) (hP : Selected G P) (e : E) :
    ∃ f, f ≠ e ∧ G.right f ∈ P := by
  obtain ⟨j,hj,hje⟩ := Set.not_subset.mp (hP e)
  obtain ⟨f,hf⟩ := G.incident j
  refine ⟨f, ?_, ?_⟩
  · intro h
    subst f
    exact hje (by simpa using hf)
  · rcases hf with heq | heq
    · exact False.elim (hje (by simp [heq,hi]))
    · exact heq ▸ hj

/-- The selected leaf estimate on each conditional tree, with a fixed
distinguished edge `e` and fixed ratio `c` even as `x` varies. -/
theorem conditional_bound (G : Graph V E) (i : V) (hi : ∀ e, G.left e = i)
    (hq : 2 ≤ q) (P : Set V) (hP : Selected G P)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → SimpleFunc Plane ℂ) (hF : ∀ e z, ‖F e z‖ ≤ 1) (N : ℕ)
    (e : E) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (x : ℝ) :
    (∑ n ∈ range N, inside hq i w (response G F σ) n [] x) ≤
      (scalarCost q * Real.log (4/c)) * density (G.right e) (F e) ([] : Path V q) x +
      (2*c) * ∑ g, density (G.right g) (F g) ([] : Path V q) x := by
  have hedge (g : E) : Joined G i (G.right g) := ⟨g, by rw [hi]⟩
  let v := pointLaw hq i w x
  have hv (t) := cond_nonneg i (w t) (hw.nonneg t) (digit hq i t x)
  have hp (t) := cond_prob G w hw i (G.right e) (hedge e) t (digit hq i t x)
  exact scalar_product_weighted v hv hp e (fun g => G.right g ∈ P)
    (selected_elsewhere G i hi P hP)
    (fun g t => density (G.right g) (F g) t x)
    (fun g t => rowMean (G.right g) (F g) t x)
    (fun g t => ‖modulated (G.right g) (F g) σ t x‖)
    (fun t => response G F σ t x)
    (fun g t => mean_le _ _ _ _) (fun g t => density_le hq _ _ (hF g) t x)
    (q_ge_one hq) (fun g t => density_child_le hq _ _ (hF g) t x)
    (fun g t => cond_integrate G hq w hw _ _ (hedge g) t (digit hq i t x) _
      (leaf_int hq _ _ (hF g) t x).norm)
    (fun g t => cond_integrate G hq w hw _ _ (hedge g) t (digit hq i t x) _
      (leaf_int hq _ _ (hF g) t x))
    (fun _ _ => norm_nonneg _)
    (fun g t => response_le hq P σ hs _ (hF g) _ t x)
    (fun g hg t => modulated_variance G hq w hw _ _ (hedge g) _ (hF g) σ P hs hg t
      (digit hq i t x) x)
    (fun t => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (fun _ => le_rfl) N hc hc1

theorem support_bound (G : Graph V E) (i : V) (hi : ∀ e, G.left e = i)
    (hq : 2 ≤ q) (P : Set V) (hP : Selected G P)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (N : ℕ) (S : E → Set Plane) (hS : ∀ g, MeasurableSet (S g))
    (F : E → SimpleFunc Plane ℂ) (hF : ∀ g z, ‖F g z‖ ≤ 1) (hz : ∀ g z, z ∉ S g → F g z = 0)
    (e : E) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (∑ n ∈ range N, level w n [] (charge G σ (fun g => F g))) ≤
      (scalarCost q * Real.log (4/c)) * square.real (S e) + (2*c) * ∑ g, square.real (S g) := by
  let root : Path V q := []
  let A := scalarCost q * Real.log (4/c)
  have hA : 0 ≤ A := mul_nonneg (by unfold scalarCost; positivity)
    (zero_le_one.trans (scalar_log hc hc1))
  let D (g : E) := density (G.right g) (F g) root
  have hd (g : E) : Integrable (D g) (μ i root) := density_int hq _ _ _ (hF g) root root
  have hsup (g : E) : (∫ x, D g x ∂μ i root) ≤ square.real (S g) := by
    have H := density_level G hq w hw g (S g) (hS g) _ (hF g) (hz g) 0
    rw [hi] at H
    exact H
  have hh (t) := response_int G i hq P σ hs F hF t t
  have dd (n) := disintegrate hq i w (response G F σ) hh n root
  calc
    _ ≤ ∑ n ∈ range N, ∫ x, inside hq i w (response G F σ) n root x ∂μ i root := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [(dd n).2]
      exact level_mono hw.nonneg n [] fun t _ => charge_le G i hi hq P σ hs F hF t
    _ ≤ ∫ x, A * D e x + (2*c) * (∑ g, D g x) ∂μ i root := by
      rw [← integral_finsetSum _ (fun n _ => (dd n).1)]
      exact integral_mono (integrable_finsetSum _ (fun n _ => (dd n).1))
        (((hd e).const_mul A).add ((integrable_finsetSum _ (fun g _ => hd g)).const_mul (2*c)))
        (conditional_bound G i hi hq P hP w hw σ hs F hF N e hc hc1)
    _ ≤ _ := by
      rw [integral_add ((hd e).const_mul A)
        ((integrable_finsetSum _ (fun g _ => hd g)).const_mul (2*c)),
        integral_const_mul, integral_const_mul, integral_finsetSum _ (fun g _ => hd g)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hsup e) hA)
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hsup g) (by positivity))

theorem restricted [Nonempty E] (G : Graph V E) (i : V) (hi : ∀ e, G.left e = i)
    (hq : 2 ≤ q) : RestrictedDyadic G q (scalarCost q + 2 * Fintype.card E) 1 := by
  intro P hP w hw σ hs N S hS hS0 hSfin F hF hz
  let n (e : E) := square.real (S e)
  have hn (e : E) : 0 < n e := ENNReal.toReal_pos (hS0 e) (hSfin e)
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_inf' univ_nonempty n
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_eq_sup' univ_nonempty n
  let c := n e / n f
  have hc : 0 < c := div_pos (hn e) (hn f)
  have hc1 : c ≤ 1 := (div_le_one (hn f)).mpr (he.symm.trans_le (inf'_le n (mem_univ f)))
  have htotal : (∑ g, n g) ≤ (Fintype.card E : ℝ) * n f := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul univ n (n f)
      (fun g _ => (le_sup' n (mem_univ g)).trans_eq hf)
  refine (support_bound G i hi hq P hP w hw σ hs N S hS F hF hz e hc hc1).trans ?_
  have hratio : 4 * (n f / n e) = 4/c := by rw [div_eq_mul_inv 4 c, inv_div]
  have hmul : c * n f = n e := div_mul_cancel₀ _ (hn f).ne'
  have herr : n e ≤ Real.log (4/c) * n e := by
    simpa using mul_le_mul_of_nonneg_right (scalar_log hc hc1) (hn e).le
  change _ ≤ (scalarCost q + 2 * Fintype.card E) * restrictedCost 1 n
  simp only [restrictedCost, he, hf, hratio, Real.rpow_one]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ 2*c))).trans ?_
  change (scalarCost q * Real.log (4/c)) * n e + _ ≤ _
  rw [show (2*c) * ((Fintype.card E:ℝ) * n f) = 2 * (Fintype.card E:ℝ) * n e by
    rw [← hmul]; ring]
  linarith only [mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α := ℝ) (Fintype.card E))]

end Star

/-- The full dyadic estimate for every finite star, including arbitrary
unselected edges and arbitrary endpoint order. -/
theorem star_theorem (G : Graph V E) (i : V)
    (hi : ∀ e, i ∈ ({G.left e,G.right e} : Set V)) (q : ℕ) (p : E → ℝ) :
    TheoremOne G q p := by
  have : Nonempty E := Fintype.card_pos_iff.mp (by have := G.many; omega)
  apply orient_transfer G i p
  intro hq
  exact dyadic_reduction _ q p _ _ (by unfold scalarCost; positivity) zero_lt_one
    (Star.restricted (orient G i) i (fun e => orient_left G i e (hi e)) hq) hq

end Entangled
