import XuGap.ActualDiagonalPointBandCorner
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)

/-- Actual band-compressed point blocks commute with the common
central algebra. All j,k come from the same literal original cut. -/
theorem actualDiagonalPoint_bandCentral (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hU:∀ y:FourMomentum,Commute X (S.U y))
    (i:ι) (x:Momentum) (j k:ℕ):
    Commute X (S.resolution.band j * (F.form i).block x j k * S.resolution.band k):=by
  let e:ℝ:=max ((j:ℝ)+1) ((k:ℝ)+1)
  rw [←actualDiagonalPoint_bandCorner F i x j k e (le_max_left _ _) (le_max_right _ _)]
  exact ((actualSectorsReadComm S X hU (slice_bounded j)).mul_right
    (actualDiagonalPoint_translationGraph F X hX hU e i x)).mul_right
      (actualSectorsReadComm S X hU (slice_bounded k))

#print axioms XuGap.actualDiagonalPoint_bandCentral
end XuGap
