module

public import Entangled.PlaneModel
public import Entangled.PlaneColumnField
public import Entangled.PlaneScaleCost

/-!
# Normalizing the velocities for the weight estimates

The time direction is divided by one plus the sum of absolute Gaussian
coordinates. The plane directions are divided by a fixed constant times
1 + β. The resulting three components at the distinguished edge all have
absolute value at most t, so the exact cone curves of §4.3 apply.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Motion Transport Finset

variable {V E : Type} [Fintype V] {t : ℝ}

theorem shiftForce_one (u : V → ℝ) : 1 ≤ shiftForce u :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem shiftForce_pos (u : V → ℝ) : 0 < shiftForce u :=
  zero_lt_one.trans_le (shiftForce_one u)

theorem coord_le_shiftForce (u : V → ℝ) (i : V) : |u i| ≤ shiftForce u :=
  (single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

namespace WindowData

variable [DecidableEq V] [Fintype E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) (r : V) (β : ℝ) {α : V → ℝ}
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (F : Functional V m)
    (p : V → ℝ) (ht : 0 < t)
    (h : Regular n D.τ (shiftEnvelope D.U D.e) t (p (G.left D.e)) (p (G.right D.e)))

theorem normalized_component {k s : ℝ} (hk : 0 < k) (ht : 0 < t) (hs : |s| ≤ k) :
    |t * s / k| ≤ t := by
  rw [abs_div, abs_of_pos hk, abs_mul, abs_of_pos ht, div_le_iff₀ hk]
  exact mul_le_mul_of_nonneg_left hs ht.le

def timeVelocity (ht : 0 < t) (u : V → ℝ) : Velocity t where
  d := t / shiftForce u
  x := t * u (G.left D.e) / shiftForce u
  y := t * u (G.right D.e) / shiftForce u
  hd := by
    rw [abs_div, abs_of_pos ht, abs_of_pos (shiftForce_pos u), div_le_iff₀ (shiftForce_pos u)]
    exact le_mul_of_one_le_right ht.le (shiftForce_one u)
  hx := normalized_component (shiftForce_pos u) ht (coord_le_shiftForce u _)
  hy := normalized_component (shiftForce_pos u) ht (coord_le_shiftForce u _)

theorem velocityBound (i j : V) (hβ : 0 ≤ β) :
    |(D.model r β hα F).vel i j| ≤ Reference.velocityCost L * (1+β) :=
  Reference.velocity_bound L
    (Reference.grid n m (fun _ _ => 1) α (fun i => zero_lt_one.trans_le (hα i).1))
    r i j hβ (fun j => (hα j).2)

def spaceVelocity (ht : 0 < t) (i : V) (hβ : 0 ≤ β) : Velocity t :=
  let v := (D.model r β hα F).vel i
  let k := Reference.velocityCost L * (1+β)
  have hk : 0 < k := mul_pos (zero_lt_one.trans_le (Reference.velocityCost_one L)) (by positivity)
  { d := 0
    x := t * v (G.left D.e) / k
    y := t * v (G.right D.e) / k
    hd := by simpa using ht.le
    hx := normalized_component hk ht (D.velocityBound r β hα F i _ hβ)
    hy := normalized_component hk ht (D.velocityBound r β hα F i _ hβ) }

theorem time_weight (u : V → ℝ)
    (hdiff : DifferentiableAt ℝ (D.model r β hα F).energy ((t,p),(t,p))) :
    let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e)
      h (D.timeVelocity ht u)
    alongWeight (D.model r β hα F).energy (t,p) (t,t • u) =
      shiftForce u * deriv (fun s => W.M s * F (W.M s,W.w s)
        ((Reference.grid n m (W.γ s) α (fun i => zero_lt_one.trans_le (hα i).1)).mass t p)) 0 := by
  intro W
  let v := D.timeVelocity ht u
  let y (j : V) := t * u j / shiftForce u
  have he : ((t,t • u) : State V) = shiftForce u • ((v.d,y) : State V) := by
    ext j
    · exact (mul_div_cancel₀ _ (shiftForce_pos u).ne').symm
    · exact (mul_div_cancel₀ _ (shiftForce_pos u).ne').symm
  rw [he, weight_scaled hdiff]
  congr 2

theorem space_weight (i : V) (hβ : 0 ≤ β)
    (hdiff : DifferentiableAt ℝ ((D.model r β hα F).current i) ((t,p),(t,p))) :
    let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e)
      h (D.spaceVelocity r β hα F ht i hβ)
    let T := D.model r β hα F
    alongWeight (T.current i) (t,p) (T.spaceVector t i) =
      (Reference.velocityCost L * (1+β)) *
        deriv (fun s => W.M s * (Reference.grid n m (W.γ s) α
          (fun j => zero_lt_one.trans_le (hα j).1)).A (F (W.M s,W.w s)) t p i) 0 := by
  intro W T
  let v := D.spaceVelocity r β hα F ht i hβ
  let k := Reference.velocityCost L * (1+β)
  have hk : 0 < k := mul_pos (zero_lt_one.trans_le (Reference.velocityCost_one L)) (by positivity)
  let y (j : V) := t * T.vel i j / k
  have he : T.spaceVector t i = k • ((v.d,y) : State V) := by
    ext j
    · exact (mul_zero k).symm
    · exact (mul_div_cancel₀ _ hk.ne').symm
  rw [he, weight_scaled hdiff]
  congr 2

end WindowData
end Entangled.ContinuousGrid
