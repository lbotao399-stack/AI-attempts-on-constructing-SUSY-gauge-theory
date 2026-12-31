import ChargeLimit.CenterSafe

/-! Both crossed equations are admissible separately. The mark may
be any tame centered polynomial and depends on the full fine field. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

variable {Y : Mark N}

theorem directed_cost (h : Admitted Y) (r : Bool) (x : Lattice N) (α : Fin 4) :
    Admitted fun U => directedCross r x α U (Y U) := by
  unfold directedCross fieldCross
  refine Admitted.sum _ fun j => Admitted.sum _ fun a => Admitted.scale ?_ _
  exact Admitted.sum _ fun s =>
    (extra_admitted h r (Equation.coarse r x j) a (x,s,a)).scale (gamma j α s)

theorem link_cost (h : Admitted Y) (x : Lattice N) (α : Fin 4) :
    Admitted fun U => linkCross x α U (Y U) :=
  ((directed_cost h false x α).add (directed_cost h true x α)).scale (1/2)

theorem spin_cost (h : Admitted Y) (β : ℝ) (x : Lattice N) (α : Fin 4) :
    Admitted fun U => spinCross β x α U (Y U) := by
  unfold spinCross
  exact Admitted.sum _ fun a => Admitted.sum _ fun t =>
    (linear_admitted h (x,t,a)).factor (slot_tame β x α t a)

end ChargeLimit.Center
