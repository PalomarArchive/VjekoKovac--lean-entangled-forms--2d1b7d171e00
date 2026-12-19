module

public import Entangled.PlaneGrowth
public import Entangled.PlaneIBPEnvelope

/-!
# Growth from bounded pairs at incident edges

Every bound by a fixed multiple of a finite sum of transverse pair
envelopes yields a valid growth majorant for the model. The summation
index can count one label per nonempty block, with repetitions allowed.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Transport.Model
open MeasureTheory Set Finset

variable {V D E I : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
    [Fintype I] (T : Model V D) {a : ℝ}

def growth_product (hL : Transverse G T.L) (r : V) (v : I → V)
    (hj : ∀ j, Joined G r (v j)) (n m : ℕ) (hn : 0 < n) (ha : 0 < a) (b : ℝ)
    (hβ : 0 < T.β) (C : ℝ)
    (h : ∀ (t : ℝ) (p : V → ℝ), 0 < t →
      T.Dominated (t,p) (C * ∑ j, boundedPair n m t (p r) (p (v j)))) :
    T.Growth a b where
  bound s := C * ∑ j, boundedPair n m s.1 (s.2 r) (s.2 (v j))
  dominates := h
  slices t ht := by
    have hu (j : I) := boundedPair_current G T.L hL (hj j) n m hn ht hβ
    simp only [point, mul_assoc C, Finset.sum_mul]
    exact (integrable_finsetSum Finset.univ (fun j _ => hu j)).const_mul C
  window := by
    have hu (j : I) := boundedPair_window G T.L hL (hj j) n m hn ha b hβ
    simp only [point, mul_assoc C, mul_div_assoc C, Finset.sum_mul, Finset.sum_div]
    exact (integrable_finsetSum Finset.univ (fun j _ => hu j)).const_mul C

def growth_pair (hL : Transverse G T.L) {r i : V} (hj : Joined G r i)
    (n m : ℕ) (hn : 0 < n) (ha : 0 < a) (b : ℝ) (hβ : 0 < T.β) (C : ℝ)
    (h : ∀ (t : ℝ) (p : V → ℝ), 0 < t →
      T.Dominated (t,p) (C * boundedPair n m t (p r) (p i))) : T.Growth a b :=
  T.growth_product hL r (fun _ : Unit => i) (fun _ => hj) n m hn ha b hβ C
    (by simpa only [Fintype.sum_unique] using h)

end Entangled.ContinuousGrid.Transport.Model
