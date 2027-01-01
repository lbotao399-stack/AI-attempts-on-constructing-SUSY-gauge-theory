import ChargeLimit.ScoreTurn

/-! A positive generator turn on either designated fine edge projects to a unit coarse coordinate. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

def needle (e : Edge N) : Edges N := fun i x => if (x,i) = e then 1 else 0

def pulse (e : Edge N) (a : Fin 3) : Links N := fun b => if b = a then needle e else 0

theorem restrict_needle (r : Bool) (e : Edge N) : down (needle (spot r e)) = needle e := by
  funext i x
  rw [Whitney.down_formula]
  change (if spot false (x,i) = spot r e then (1:ℝ) else 0) +
    (if spot true (x,i) = spot r e then (1:ℝ) else 0) = _
  cases r <;> simp [Equation.spot_eq_iff,needle]

@[simp] lemma no_turn (r : Bool) (e : Edge N) (a : Fin 3) (U : GaugeField (N*2)) :
    Adapter.legacy r e a 0 U = U := by simp [Adapter.legacy]

lemma turn_at_one (r : Bool) (e : Edge N) (a : Fin 3) (t : ℝ) :
    Adapter.legacy r e a t 1 = Function.update (1 : GaugeField (N*2)) (spot r e) (Adapter.old a t) := by
  cases r <;> simp [Adapter.incoming,Adapter.outgoing]

lemma axis_path (a : Fin 3) :
    Path (Adapter.old a) (fun b => if b = a then 1 else 0) := by
  have he : gen (fun b => if b = a then 1 else 0) = (-Complex.I/2) • pauli a := by
    simp [gen,apply_ite Complex.ofReal,mul_ite,ite_smul]
  unfold Path
  rw [he]
  exact ⟨by simp [Adapter.old,arc_zero],fun i j => Adapter.tangent a i j⟩

theorem pulse_tangent (r : Bool) (e : Edge N) (a : Fin 3) :
    Tangent (fun t => Adapter.legacy r e a t 1) (pulse (spot r e) a) := by
  intro x i
  by_cases he : (x,i) = spot r e
  · simp only [turn_at_one,pulse,needle,he,Function.update_self,ite_true,ite_apply,
      Pi.zero_apply]
    exact axis_path a
  simp only [turn_at_one,pulse,needle,Function.update_of_ne he,ite_apply,if_neg he,
    Pi.zero_apply,ite_self]
  refine ⟨rfl,fun i j => ?_⟩
  simp [gen]
  exact hasDerivAt_const _ _

end ChargeLimit.Tree
