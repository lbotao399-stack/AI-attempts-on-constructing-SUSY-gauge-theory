import ChargeLimit.ScoreChain
import ChargeLimit.ScorePolar

/-! A fixed-link derivative of the logarithmic derivative. On an optimal lift this is the actual Schur force, separately at either endpoint. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

theorem Tangent.logSlope (h : Tangent u D) (β : ℝ) (r : Bool) (e : Edge N) (a : Fin 3) :
    HasDerivAt (fun t => Adapter.logSlope r (wilsonFamily N β K.valid) e a (u t))
      ((-pairing D (pulse (spot r e) a) / 2) * (β/2 + shift K)) 0 := by
  have hf : active (u 0) c := fun p => by
    rw [h.cold,Force.loop]
    simpa [Paper.plaquette] using K.valid.one
  have he := HasDerivAt.fun_sum (u:=Force.faces N) (fun p _ => h.term K β r e a p)
  rw [← Finset.sum_mul,← Finset.sum_div,Finset.sum_neg_distrib] at he
  apply he.congr_of_eventuallyEq
  exact (activity K.valid h.cont hf).mono (fun _ ht => split_score K ht _ _ _ _)

def responseLink (β : ℝ) (r : Bool) (e : Edge N) (a : Fin 3)
    (U : GaugeField (N*2)) :=
  (4/β) * Adapter.logSlope r (wilsonFamily N β K.valid) e a U

def inducedForce (A : Edges N) (e : Edge N) := -Whitney.induced A (needle e) / 2

theorem Tangent.force (h : Tangent u D) (hd : Aligned D A) (hb : β ≠ 0)
    (r : Bool) (e : Edge N) (a : Fin 3) :
    HasDerivAt (fun t => responseLink K β r e a (u t))
      (factor K β * inducedForce (A a) e) 0 := by
  apply ((h.logSlope K β r e a).const_mul (4/β)).congr_deriv
  rw [inducedForce,← schur_force hd r,factor]
  field_simp
  ring

end ChargeLimit.Tree
