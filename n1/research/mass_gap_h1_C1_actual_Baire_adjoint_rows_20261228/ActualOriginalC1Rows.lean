import XuGap.ActualLocalRowRegular
import XuGap.ActualOriginalEvenAdjointWard
import XuGap.ActualOriginalOddSpatial
noncomputable section
open MeasureTheory Set Metric Real
open scoped InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (B:Module.End ℂ S.resolution.smooth) {r:ℝ} {E:ℝ} (he:0<E)
theorem actualOriginalEven_rows (hLocal:B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false)
 (hQ:∀ i:Fin 2,oddDiff (X.fields.susy.Q i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hbar:∀ i:Fin 2,oddDiff (X.fields.susy.bar i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hP:∀ i:Fin 4,oddDiff (X.fields.susy.P i) B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false):
    ∃ C:ℝ,0≤C∧∀ a b c d {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∃ Y:H→L[ℂ] H,(∀ v:H,Y v=S.cut E (actualCenteredCore X B (X.energy.core he.le v):H))∧
        ‖S.read (actualTransverseCropSymbol E he.le a b c d)*Y*S.read (actualTransverseCropSymbol E he.le a b c d)‖≤C*√δ:=by
  obtain ⟨G,hG,hAdj⟩:=actualLocalRow_formalAdj X.fields hLocal
  exact actualOriginalEven_adjointCenteredCrop X B G hAdj
    (actualLocalRow_regular X.fields hLocal) (actualLocalRow_regular X.fields hG) hLocal hQ hbar hP he
theorem actualOriginalOdd_rows (hLocal:B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true) :
    ∃ C:ℝ,0≤C∧∀ F:H→L[ℂ] H,‖F‖≤1→S.cut E*F=F→
      ∀ g:Spatial→ℂ,Continuous g→Integrable g→Integrable (fun x=>‖g x‖^2)→∀ v:H,
        ‖∫ y,g y • (actualSpatialOdd S B y (X.energy.core he.le (F v)):H)‖^2≤
        C*‖v‖^2*(volume.real (closedBall (0:Spatial) (6*r))*∫ x,‖g x‖^2):=by
  obtain ⟨G,hG,hAdj⟩:=actualLocalRow_formalAdj X.fields hLocal
  exact actualOriginalOdd_spatial X B G hAdj (actualLocalRow_regular X.fields hLocal)
    (actualLocalRow_regular X.fields hG) hLocal hG he
#print axioms XuGap.actualOriginalEven_rows
#print axioms XuGap.actualOriginalOdd_rows
end XuGap
