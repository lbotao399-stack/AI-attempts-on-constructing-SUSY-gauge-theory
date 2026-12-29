import XuGap.ActualCenterPVMFromClosedAbelian
import XuGap.ActualCommonCenterStarAlgebra
noncomputable section
open Set Filter Topology MeasureTheory
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
 (hGround:S.cut 0 F.vacuum=F.vacuum)
 (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
 (w:ℕ→H) (hw:DenseRange w) (h0:w 0=F.vacuum)
include hDense hGround hTrans hw h0 in
/-- Actual original W* center gives actual central PVM and cyclic simple
multipliers on the SAME original Ω, from the literal GraphComm itself.
This closes the central spectral existence source (conditional on
named original physical continuum source, not on a postulated PVM). -/
theorem actualCommonCenterPVM_exists :
    ∃ X:Type,∃ m:MeasurableSpace X,letI:=m
      ∃ p:Set X→H→L[ℂ]H,ActualCentralPVM (F:=F) p∧ActualCentralPVMCyclicSimple (F:=F) p:=
  actualCenterPVMFromClosedAbelian F (actualCommonCenterStarAlgebra F)
    (actualCommonCenterStarAlgebra_closed F)
    (actualCommonCenterStarAlgebra_mulComm F hDense hGround hTrans) (fun _=>Iff.rfl)
    w hw h0
#print axioms XuGap.actualCommonCenterPVM_exists
end XuGap
