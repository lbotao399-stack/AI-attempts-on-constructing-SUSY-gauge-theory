import XuGap.ActualFiniteWardRoster
import XuGap.ActualOriginalEvenCentered
noncomputable section
open Set Metric Real
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (B:Module.End ℂ S.resolution.smooth)
 (hReg:ActualSeminormRegular S B) (hSym:B.IsSymmetric)
 {r:ℝ} (hLocal:B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false)
 (hQ:∀ i:Fin 2,oddDiff (X.fields.susy.Q i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hbar:∀ i:Fin 2,oddDiff (X.fields.susy.bar i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hP:∀ i:Fin 4,oddDiff (X.fields.susy.P i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false)
 {E:ℝ} (he:0<E)
include hReg hSym hLocal hQ hbar hP in
theorem actualFiniteEven_centeredCrop :
    ∃ C:ℝ,0≤C∧∀ a b c d {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∃ Y:H→L[ℂ] H,(∀ v:H,Y v=S.cut E (actualCenteredCore X B (X.energy.core he.le v):H))∧
        ‖S.read (actualTransverseCropSymbol E he.le a b c d)*Y*S.read (actualTransverseCropSymbol E he.le a b c d)‖≤C*√δ:=by
  have hv (z:ℂ):oddDiff (X.fields.susy.spin z) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true∧
      oddDiff (X.fields.susy.spin z*X.fields.susy.spin z) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false:=
    actualLocalSpin_square_rows X B _ false hQ hbar hP z
  exact actualOriginalEven_centeredCrop X B hReg hSym hLocal (fun z=>(hv z).1) (fun z=>(hv z).2) he
#print axioms XuGap.actualFiniteEven_centeredCrop
end XuGap
