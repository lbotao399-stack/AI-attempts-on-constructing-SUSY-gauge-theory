import ChargeLimit.ScoreMixed
import ChargeLimit.ScoreNeedle
import ChargeLimit.TreeAction
import ChargeLimit.LeafRegular

/-! Differentiating the actual plaquette trace force in a background tangent. Both signs and the color contraction are fixed. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

def struck (r : Bool) (e : Edge N) (a : Fin 3) (p : Force.Face N)
    (U : GaugeField (N*2)) :=
  _root_.deriv (fun s => Force.tr (Force.loop p (Adapter.legacy r e a s U))) 0

theorem trace_slope (r : Bool) (e : Edge N) (a : Fin 3) (p : Force.Face N)
    (U : GaugeField (N*2)) :
    HasDerivAt (fun s => Force.tr (Force.loop p (Adapter.legacy r e a s U)))
      (struck r e a p U) 0 := by
  obtain ⟨_,X,_,h⟩ := turning r e a p
  have ht : HasDerivAt (fun s => Force.tr (Force.loop p (Adapter.legacy r e a s U)))
      (realTrace (X U)) 0 := realTrace.hasFDerivAt.comp_hasDerivAt _ (h U)
  exact ht.differentiableAt.hasDerivAt

lemma cold_strike (r : Bool) (e : Edge N) (a : Fin 3) (p : Force.Face N) :
    struck r e a p 1 = 0 := by
  obtain ⟨_,X,_,h⟩ := turning r e a p
  rw [struck,displace (h 1)]
  simp [Force.loop,plaquette]

theorem Tangent.strike (h : Tangent u D) (r : Bool) (e : Edge N) (a : Fin 3)
    (p : Force.Face N) :
    HasDerivAt (fun t => struck r e a p (u t))
      (-(∑ b, flux D p b * flux (pulse (spot r e) a) p b) / 2) 0 := by
  obtain ⟨_,X,hX,hd⟩ := turning r e a p
  let F (t s : ℝ) := Force.loop p (Adapter.legacy r e a s (u t))
  have h₁ : Path (fun t => F t 0) (flux D p) := by
    simp only [F,no_turn]
    exact h.loop p
  have h₂ : Path (F 0) (flux (pulse (spot r e) a) p) := by
    simp only [F,h.cold]
    exact (pulse_tangent r e a).loop p
  exact mixed (F:=F) (X:=fun t => X (u t)) h₁ h₂ (fun t => hd (u t))
    (hX.continuousAt.comp h.cont)

end ChargeLimit.Tree
