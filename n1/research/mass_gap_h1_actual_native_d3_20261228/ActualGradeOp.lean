import XuGap.ActualDiagonalOp
import XuGap.ActualNativeChargeRaw
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H}
  (X:ContinuumSector S L ι) (e:ℕ→ℝ) (hp:∀ n,0<e n) (U:Ultrafilter ℕ)
def actualGradeOp:ActualDiagonalOp S e where
  F:=actualOriginalGrade X
  degree:=0
  raw:=actualOriginalGrade_rawEq13 X e hp
  cut:=actualOriginalGrade_cut X e hp

#print axioms XuGap.ActualUltraPreHilbert.actualGradeOp
end ActualUltraPreHilbert
end XuGap
