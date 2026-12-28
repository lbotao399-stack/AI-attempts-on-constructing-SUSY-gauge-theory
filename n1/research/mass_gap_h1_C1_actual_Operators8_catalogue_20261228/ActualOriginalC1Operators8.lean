import XuGap.ActualOperators8Catalogue
import XuGap.ActualCatalogueMomentum
import XuGap.ActualOriginalC1Rows
noncomputable section
open Set Metric Real
namespace XuGap
set_option maxHeartbeats 1000000
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (B:Module.End ℂ S.resolution.smooth) {r:ℝ} {E:ℝ} (he:0<E)
theorem actualOriginalEven_operators8 (K:ActualOperators8Labels X.fields)
 (hLocal:B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) false):
    ∃ C:ℝ,0≤C∧∀ a b c d {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∃ Y:H→L[ℂ] H,(∀ v:H,Y v=S.cut E (actualCenteredCore X B (X.energy.core he.le v):H))∧
        ‖S.read (actualTransverseCropSymbol E he.le a b c d)*Y*S.read (actualTransverseCropSymbol E he.le a b c d)‖≤C*√δ:=by
  let C:=actualCatalogue_operators8 X.fields K
  apply actualOriginalEven_rows X B (r:=r) (E:=E) he hLocal
  · intro a
    have h:=actualCatalogue_qRow X.fields C a (O:=closedBall (0:Momentum) r) (p:=false) (A:=B) hLocal
    simpa only [gradedDiff,Bool.false_eq_true,if_false,Bool.not_false] using h
  · intro a
    have h:=actualCatalogue_barRow X.fields C a (O:=closedBall (0:Momentum) r) (p:=false) (A:=B) hLocal
    simpa only [gradedDiff,Bool.false_eq_true,if_false,Bool.not_false] using h
  · intro j
    exact actualCatalogue_pRow X.fields C j (O:=closedBall (0:Momentum) r) (p:=false) (A:=B) hLocal
#print axioms XuGap.actualOriginalEven_operators8
end XuGap
