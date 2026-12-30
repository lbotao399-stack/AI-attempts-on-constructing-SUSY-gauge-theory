import TwistedVacuum.Ordering
import TwistedVacuum.Expansion
import TwistedVacuum.PairedBlock

/-! The signed sandwiched generators are exactly the full quadratic actions in paired coordinates. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable {J : Type} [Fintype J]

theorem decompose (r : State Q) (H G : Mat Q) (s : J → ℝ) (v : J → Q → ℂ)
    (ht : Matrix.trace G = 0) (X : Carrier Q) :
    quantize (twoSides r) (packed H G s v) X =
      many H * X + X * many G +
        ((∑ l, s l • both (emit true (v l)) (emit true (v l)) X) +
          ∑ l, s l • both (emit false (v l)) (emit false (v l)) X) := by
  simp only [quantize,twoSides,packed,sideAct,Fintype.sum_prod_type,Fintype.sum_bool,
    Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  rw [resolved_left,resolved_right _ ht,resolved_creation,resolved_removal]
  abel

#print axioms TwistedVacuum.decompose

end TwistedVacuum
end
