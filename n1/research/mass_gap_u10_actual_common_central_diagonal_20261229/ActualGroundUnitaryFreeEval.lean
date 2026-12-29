import XuGap.ActualGroundUnitarySum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
noncomputable section
open Set
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

/-- Free finite actual compact-word combinations. This avoids assuming
that a word has unique evaluation on the common vacuum. -/
def actualGroundEval (u:H):(List (ActualGroundAtom F)→₀ℂ)→ₗ[ℂ]H:=
  Finsupp.linearCombination ℂ (fun l=>actualGroundAtomColumn l u)

theorem actualGroundUnitary_evalNorm (Z:H→L[ℂ]H)
    (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
    (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
    (u:H) (c:List (ActualGroundAtom F)→₀ℂ):
    ‖actualGroundEval (F:=F) (Z u) c‖=‖actualGroundEval (F:=F) u c‖:=by
  rw [actualGroundEval,Finsupp.linearCombination_apply,actualGroundEval,Finsupp.linearCombination_apply]
  exact actualGroundUnitary_sumNorm Z hZ hComm c.support id c u

theorem actualGroundUnitary_evalKer (Z:H→L[ℂ]H)
    (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
    (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
    (u:H):
    LinearMap.ker (actualGroundEval (F:=F) u)≤LinearMap.ker (actualGroundEval (F:=F) (Z u)):=by
  intro c hc
  apply LinearMap.mem_ker.mpr
  apply norm_eq_zero.mp
  rw [actualGroundUnitary_evalNorm Z hZ hComm u c,LinearMap.mem_ker.mp hc,norm_zero]

#print axioms XuGap.actualGroundUnitary_evalNorm
#print axioms XuGap.actualGroundUnitary_evalKer
end XuGap
