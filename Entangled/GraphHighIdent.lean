module

public import Entangled.GraphHighFactor
public import Entangled.GraphInc

/-!
# Restoring the graph variables in the incidence costs

The two high-mode square terms have exactly the original kernels.
The weight in the second term is one for an internal distinguished
edge and its absolute kernel for an external distinguished edge.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle.Local

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype D] [Nonempty D] [DecidableEq D]
    {G : Graph V E} {e : E} {r s t : V} {K B : ℝ} (d : Local G e D K B)
    (he : touch G r e) (hs : ¬ touch G s e) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)

include hrs hst

theorem high_first :
    Modes.starA (d.inside he s t).mass (d.incidence he hs hrt).x (d.inside he s t).F
      (d.incidence he hs hrt).z = High.outer G d.μ d.σ d.F r (fun _ => 1) := by
  rw [funext (d.incidence_x he hs hrt), d.incidence_F he hs hrt, d.incidence_z he hs hrt]
  exact High.starA_eq G d.μ d.σ d.F d.nonneg hrs hrt hst

theorem high_third :
    Modes.starC (d.inside he s t).mass (d.incidence he hs hrt).w
      (Function.uncurry (d.inside he s t).W) (d.inside he s t).J (d.incidence he hs hrt).z =
      High.outer G d.μ d.σ d.F t
        (fun x => if decide (¬ touch G t e) then |edgeVal G d.F x e| else 1) := by
  have hw : Function.uncurry (d.inside he s t).W =
      fun u => block G d.σ d.F t r s r u.1 u.2 := funext (d.incidence_W he hs hrt)
  rw [hw, d.incidence_J he hs hrt, d.incidence_z he hs hrt]
  exact High.starC_eq G d.μ d.σ d.F d.nonneg he hs hrs hrt hst

end Entangled.Atom.Triangle.Local
