import YM.CF.Scree.Locus
import YM.CF.Pastry.Bliss
/-! Exact literal original Gully setD scalar/full Cipher difference.
Use the actual nursery/tank and original Pastry.expReal. The common
hollow scalar is factored BEFORE any residual estimate. No artificial
volume-exp price or full-vs-retained smallness is assumed. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Pastry YM.CF.Scree Matrix Finset NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortHollowFullTank432(P:Op n)(hP:IsStarProjection P)(V:ribbon n):
    tank P (exp V)-tank P (exp (hollow (pane V)))=
      Complex.exp (pane V) • (exp ((nursery P hP).cook (V-hollow (pane V)))-1):=by
  let z:=pane V
  let Q:=V-hollow z
  have hv:V=hollow z+Q:=by unfold Q; abel
  have h₁:tank P (exp V)=Complex.exp z • exp ((nursery P hP).cook Q):=by
    rw [hv,tank_eq _ _ hP,expReal]
  have h₂:tank P (exp (hollow z))=Complex.exp z • (1:FC n):=by
    rw [show hollow z=hollow z+(0:ribbon n) by simp,tank_eq _ _ hP,expReal,map_zero,exp_zero]
  rw [h₁,h₂,←smul_sub]
theorem actualPortHollowFullMarkedRead432(P:Op n)(hP:IsStarProjection P)(V:ribbon n)
    (M:FC n)(k r:Wave n):
    inner ℂ r (acts M (acts (tank P (exp V)) k))-
      inner ℂ r (acts M (acts (tank P (exp (hollow (pane V)))) k))=
      Complex.exp (pane V)*inner ℂ r
        (acts M (acts (exp ((nursery P hP).cook (V-hollow (pane V)))-1) k)):=by
  rw [←inner_sub_right,←map_sub,←act_sub,actualPortHollowFullTank432 P hP V,act_smul,map_smul,inner_smul_right]
theorem actualPortHollowFullReadBound432(P:Op n)(hP:IsStarProjection P)(V:ribbon n)
    (M:FC n)(k r:Wave n):
    ‖inner ℂ r (acts M (acts (tank P (exp V)) k))-
      inner ℂ r (acts M (acts (tank P (exp (hollow (pane V)))) k))‖≤
      ‖Complex.exp (pane V)‖*(‖r‖*(‖M‖*
        (‖exp ((nursery P hP).cook (V-hollow (pane V)))-1‖*‖k‖))):=by
  rw [actualPortHollowFullMarkedRead432 P hP V,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((acts M).le_opNorm _).trans (by
      rw [show ‖acts M‖=‖M‖ from Matrix.l2_opNorm_toEuclideanCLM _]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((acts (exp ((nursery P hP).cook (V-hollow (pane V)))-1)).le_opNorm k).trans_eq (by
        rw [show ‖acts ((exp ((nursery P hP).cook (V-hollow (pane V)))-1):FC n)‖=‖exp ((nursery P hP).cook (V-hollow (pane V)))-1‖ from Matrix.l2_opNorm_toEuclideanCLM _]))) (norm_nonneg _))
end
end Paper
#print axioms Paper.actualPortHollowFullTank432
#print axioms Paper.actualPortHollowFullMarkedRead432
#print axioms Paper.actualPortHollowFullReadBound432
