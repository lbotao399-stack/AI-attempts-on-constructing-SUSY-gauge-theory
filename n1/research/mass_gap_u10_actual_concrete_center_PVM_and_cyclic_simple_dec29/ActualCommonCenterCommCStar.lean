import XuGap.ActualCommonCenterStarAlgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import XuGap.ActualClosedAbelianCStar
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
 (hGround:S.cut 0 F.vacuum=F.vacuum)
 (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
include hDense hGround hTrans in
def actualCommonCenterCommCStar : CommCStarAlgebra (actualCommonCenterStarAlgebra F) :=
  actualClosedAbelianCStar (actualCommonCenterStarAlgebra F) (actualCommonCenterStarAlgebra_closed F)
    (actualCommonCenterStarAlgebra_mulComm F hDense hGround hTrans)
#print axioms XuGap.actualCommonCenterCommCStar
end XuGap
