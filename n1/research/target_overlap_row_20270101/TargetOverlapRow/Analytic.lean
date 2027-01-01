import TargetOverlapRow.Disk

/-! Complex differentiability on a common open set for the exact and truncated projectors. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def good (A H : Op n) : Set ℂ := {z | ‖slack (A + z • H)‖ < rate}

theorem good_open (A H : Op n) : IsOpen (good A H) :=
  isOpen_lt (continuous_slack.comp (continuous_const.add
    (continuous_id.smul continuous_const))).norm continuous_const

omit [Nonempty n] in
theorem term (A H : Op n) (k : ℕ) :
    Differentiable ℂ (fun z : ℂ => rsTerm (A + z • H) k) := by
  unfold rsTerm slack
  fun_prop

theorem series (A H : Op n) :
    DifferentiableOn ℂ (fun z : ℂ => rsEval (A + z • H)) (good A H) :=
  Complex.differentiableOn_tsum_of_summable_norm
    (F := fun k (z : ℂ) => rsTerm (A + z • H) k)
    (summable_geometric_of_lt_one rate_pos.le rate_lt)
    (fun k => (term A H k).differentiableOn) (good_open A H)
    (fun k _ hz => rsTerm_bound (le_of_lt hz) k)

theorem residual (A H : Op n) (m : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ => projector (A + z • H) - approxP (A + z • H) m)
      (good A H) := by
  have p := series A H
  have s : Differentiable ℂ (fun z : ℂ => rsApprox (A + z • H) m) :=
    Differentiable.fun_sum fun k _ => term A H k
  unfold projector polarity approxP
  fun_prop

end
end TargetOverlapRow

#print axioms TargetOverlapRow.good
#print axioms TargetOverlapRow.good_open
#print axioms TargetOverlapRow.term
#print axioms TargetOverlapRow.series
#print axioms TargetOverlapRow.residual
