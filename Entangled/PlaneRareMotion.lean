module

public import Entangled.PlaneRarePath
public import Entangled.PlaneScaleTest

/-!
# Weight budget of a distinguished star

The ordinary and mixed derivatives are transported from the original
resolvent entries of §4.3 by a nested neighbourhood identity. The
mixed bound does not require the available half of Qᵢᵢ.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.RareStar
open Matrix Spectral Set Motion Filter
open scoped Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
    {L : Forms V} {P : Set V} {n m : ℕ} (A : RareStar V (Fin (m+2)))
    (D : WindowData G P L n m) {rev : Bool} (fit : A.Fits D rev)
    {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) {t l : ℝ}
    (hn : 0 < n) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hf : ∀ i ∈ A.s, ∀ x y, |A.F i x y| ≤ 1)

include fit in
omit [Fintype V] [DecidableEq V] in
theorem avoids (i : V) (hi : i ∈ A.s) :
    i ≠ G.left D.e ∧ i ≠ G.right D.e := by
  have hr := A.ordinary_ne_row hi
  have ha := A.ordinary_ne_exceptional hi
  rw [fit.row] at hr
  rw [fit.col] at ha
  cases rev
  · exact ⟨hr,ha⟩
  · exact ⟨ha,hr⟩

include fit hn hl hlb hf

omit [Fintype V] in
theorem change_bound (p : V → ℝ) (ht : 0 < t)
    (h : Regular n D.τ (shiftEnvelope D.U D.e) t (p (G.left D.e)) (p (G.right D.e)))
    (v : Velocity t) (i : V) :
    let W := coneCurve n (G.distinct D.e) p ht D.cutoff (shiftEnvelope_bounds D.unit D.e) h v
    |deriv (fun s => A.change hα W i l s 0) 0| ≤ pathCost A.s l * (W.M 0 * W.e) ∧
    |deriv (fun s => deriv (A.change hα W i l s) 0) 0| ≤
      (6 * pathCost A.s l) * (W.M 0 * W.e) := by
  intro W
  let V' := fun k : A.s => k.val
  let F' := fun k : A.s => A.F k
  let q := traceIndex V' i
  let r := if rev then G.right D.e else G.left D.e
  let a := if rev then G.left D.e else G.right D.e
  let T := fun x y => (shiftInput D.U D.e (if rev then (y,x) else (x,y))).re
  let μ := varianceMass n m α t p
  let za := decide (G.left D.e = i)
  let zb := decide (G.right D.e = i)
  let x := pathSlice n m p ht hα r (if rev then zb else za)
  let y := pathSlice n m p ht hα a (if rev then za else zb)
  let c := pathAux n m p ht hα V' q W
  let J := fun s u => W.M s * rarePotential l
    (W.normEdge r a (μ r) (μ a) T s (MoveDual.density x.z u) (MoveDual.density y.z u))
    (W.normBlock r (μ r) (pathColumns n m α t p V' F') s
      (MoveDual.density x.z u) (MoveDual.density c.z u))
  have hd : (A.change hα W i l) =ᶠ[𝓝 (0:ℝ)] J := by
    have hr : r = A.r := fit.row.symm
    have ha : a = A.a := fit.col.symm
    have he : T = A.U := funext fun x => funext fun y => (fit.raw x y).symm
    have hx : (if rev then zb else za) = decide (r = i) := by cases rev <;> rfl
    have hy : (if rev then za else zb) = decide (a = i) := by cases rev <;> rfl
    filter_upwards [W.diffM.continuousAt.eventually (lt_mem_nhds W.pos)] with s hs
    funext u
    unfold J x y
    rw [hx, hy, hr, ha, he]
    change W.M s * rarePotential l ((A.reweight (W.M s,W.w s)).S (varied hα W i s u))
      (A.C (varied hα W i s u)) = _
    rw [A.varied_edge ht hα W, A.varied_block ht hα W (A.avoids D fit) i s u hs]
  obtain ⟨_,_,_,ha,hb⟩ :=
    cone_resolvent_entries G D.e D.U n p ht D.cutoff D.unit hα h v hn hl hlb
      rev za zb V' (fun k => A.avoids D fit _ k.property) q F' (fun k => hf k k.property)
  have he : (fun s => A.change hα W i l s 0) =ᶠ[𝓝 (0:ℝ)] (fun s => J s 0) :=
    hd.mono fun _ eq => congrFun eq 0
  have he' : (fun s => deriv (A.change hα W i l s) 0) =ᶠ[𝓝 (0:ℝ)]
      (fun s => deriv (J s) 0) := hd.mono fun _ eq => congrArg (fun f : ℝ → ℝ => deriv f 0) eq
  rw [he.deriv_eq, he'.deriv_eq, mul_left_comm (pathCost A.s l),
    mul_left_comm (6 * pathCost A.s l)]
  exact ⟨ha,hb⟩

theorem motion (β : ℝ) (hβ : 0 ≤ β) :
    D.MotionBound A.r β hα (A.functional l)
      (pathCost A.s l) ((Reference.velocityCost L * (1+β)) * (6 * pathCost A.s l)) := by
  have had := A.admissible D fit hα β hn hl hlb
  constructor
  · intro t p ht h v W
    have he := (A.change_bound D fit hα hn hl hlb hf p ht h v A.r).1
    simp only [change, varied, zero_smul, add_zero] at he
    exact he
  · intro t p ht h v i W
    have he := (A.change_bound D fit hα hn hl hlb hf p ht h v i).2
    have h₀ : D.data (t,p) = (W.M 0,W.w 0) := D.curve_data_zero p ht h v
    have hs := had.smooth t p ht
    simp only [WindowData.model, h₀] at hs
    have hg := A.derivative_near hα W i (l := l) hs
    rw [hg.deriv_eq] at he
    have hn' := zero_le_one.trans (Reference.velocityCost_one L)
    have hq := had.nonneg t p ht i
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_assoc (Reference.velocityCost L * (1+β))]
    exact mul_le_mul_of_nonneg_left he (by positivity)

end Entangled.ContinuousGrid.RareStar
