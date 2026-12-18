module

public import Entangled.DivisionLine
public import Entangled.SegmentAverage
public import Entangled.DivisionFar

/-!
# A finite order estimate for removing a coordinate factor

The average of a derivative controls the quotient when the coordinate
is small, including when it vanishes. Away from the hyperplane division
by the coordinate has locally uniform derivative bounds. All constants
depend on the requested orders, independently of the Schwartz function.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer
open MeasureTheory Set SchwartzMap
open scoped LineDeriv Topology ContDiff

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem bounded_derivs (f : 𝓢(V → ℝ, ℂ)) (n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  refine ⟨SchwartzMap.seminorm ℝ 0 n f, fun x => ?_⟩
  simpa only [pow_zero, one_mul] using le_seminorm ℝ 0 n f x

theorem divideAt_smooth (i : V) (f : 𝓢(V → ℝ, ℂ)) : ContDiff ℝ ∞ (divideAt i f) :=
  segmentAverage_smooth (shrink_continuous i) (shrink_norm i)
    ((∂_{Green.dir i} f).smooth ⊤) (bounded_derivs _)

theorem division_near (i : V) (f : 𝓢(V → ℝ, ℂ)) (k n : ℕ) {B : ℝ} (_hB : 0 ≤ B)
    (h₀ : SchwartzMap.seminorm ℝ 0 n (∂_{Green.dir i} f) ≤ B)
    (hk : SchwartzMap.seminorm ℝ k n (∂_{Green.dir i} f) ≤ B)
    (x : V → ℝ) (hx : |x i| ≤ 1) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (divideAt i f) x‖ ≤ B := by
  have H (C : ℝ) := segmentAverage_norm (C := C) (shrink_continuous i) (shrink_norm i)
    ((∂_{Green.dir i} f).smooth ⊤) (bounded_derivs _) n x
  rcases le_or_gt ‖x‖ 1 with h|h
  · apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)).trans
    apply H
    intro t _
    simpa only [pow_zero, one_mul] using
      (le_seminorm ℝ 0 n (∂_{Green.dir i} f) (shrink i t x)).trans h₀
  · rw [← le_div_iff₀' (pow_pos (zero_lt_one.trans h) k)]
    apply H
    intro t _
    rw [le_div_iff₀' (pow_pos (zero_lt_one.trans h) k)]
    have ht := (le_max_iff.mp (shrink_weight hx t)).resolve_left h.not_ge
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht k)
      (norm_nonneg _)).trans ((le_seminorm ℝ k n _ _).trans hk)


/-- Uniform inequalities for any requested finite rectangle of orders. -/
private theorem divide_rect (i : V) (m : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(V → ℝ, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ k ≤ d, ∀ n ≤ d, SchwartzMap.seminorm ℝ k n f ≤ B) →
      (∀ x : V → ℝ, x i = 0 → f x = 0) →
      ∀ k ≤ m, ∀ n ≤ m, ∀ x : V → ℝ, ‖x‖ ^ k *
        ‖iteratedFDeriv ℝ n (divideAt i f) x‖ ≤ C * B := by
  let L := LineDeriv.lineDerivOpCLM ℝ 𝓢(V → ℝ, ℂ) (Green.dir i)
  obtain ⟨d,C,hC,hL⟩ := clm_finite_order L m
  choose D hD hd using division_far i
  obtain ⟨R,hR⟩ := (Set.finite_range
    (fun p : Fin (m+1) × Fin (m+1) => D p.1 p.2)).bddAbove
  refine ⟨max d m, max C R, le_max_of_le_left hC, ?_⟩
  intro f B hB hf hz k hk n hn x
  rcases le_total |x i| 1 with h|h
  · have hu := hL f B hB (fun a ha b hb =>
      hf a (le_max_of_le_left ha) b (le_max_of_le_left hb))
    exact (division_near i f k n (mul_nonneg hC hB)
      (hu 0 (Nat.zero_le _) n hn) (hu k hk n hn) x h).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  · have hkr : D k n ≤ R := hR
      ⟨(⟨k, Nat.lt_succ_of_le hk⟩, ⟨n, Nat.lt_succ_of_le hn⟩),rfl⟩
    exact (hd k n f _ (divideAt_spec i f hz) B hB
      (fun j hj => hf k (le_max_of_le_right hk) j (le_max_of_le_right (hj.trans hn))) x h).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right hkr) hB)

private theorem divide_decay (i : V) (f : 𝓢(V → ℝ, ℂ))
    (hf : ∀ x : V → ℝ, x i = 0 → f x = 0) (k n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (divideAt i f) x‖ ≤ C := by
  obtain ⟨d,C,_,hl⟩ := divide_rect i (max k n)
  obtain ⟨B,hB⟩ := (Set.finite_range (fun p : Fin (d+1) × Fin (d+1) =>
    SchwartzMap.seminorm ℝ p.1 p.2 f)).bddAbove
  refine ⟨C * max B 0, hl f _ (le_max_right _ _) ?_ hf k (le_max_left _ _) n (le_max_right _ _)⟩
  intro a ha b hb
  exact le_max_of_le_left (hB ⟨(⟨a, Nat.lt_succ_of_le ha⟩, ⟨b, Nat.lt_succ_of_le hb⟩),rfl⟩)

/-- Division of a Schwartz function vanishing on a coordinate hyperplane,
with finite-seminorm dependence fixed before the input is given. -/
theorem division_coordinate (i : V) (m : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(V → ℝ, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ k ≤ d, ∀ n ≤ d, SchwartzMap.seminorm ℝ k n f ≤ B) →
      (∀ x : V → ℝ, x i = 0 → f x = 0) →
      ∃ g : 𝓢(V → ℝ, ℂ), (∀ x, (x i : ℝ) • g x = f x) ∧
        (∀ k ≤ m, ∀ n ≤ m, SchwartzMap.seminorm ℝ k n g ≤ C*B) := by
  obtain ⟨d,C,hC,hl⟩ := divide_rect i m
  refine ⟨d,C,hC,?_⟩
  intro f B hB hb hf
  let g : 𝓢(V → ℝ, ℂ) := ⟨divideAt i f, divideAt_smooth i f, divide_decay i f hf⟩
  refine ⟨g,divideAt_spec i f hf,?_⟩
  intro k hk n hn
  exact SchwartzMap.seminorm_le_bound ℝ k n g (mul_nonneg hC hB) (hl f B hB hb hf k hk n hn)

end Entangled.Transfer
