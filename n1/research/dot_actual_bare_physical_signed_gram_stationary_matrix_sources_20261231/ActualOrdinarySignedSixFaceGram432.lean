import ActualOrdinarySignedPhysicalCurvatureGram432

/-! Six actual sorted physical faces equal half of both ordered
orientations. Combined with actual raw H signed covariance this
closes the complete channel curvature Gram on one momentum. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHistFaceAxesSix432:
    orderedFaceAxis actualHistFace01_432 0=0 ∧ orderedFaceAxis actualHistFace01_432 1=1 ∧
    orderedFaceAxis actualHistFace02_432 0=0 ∧ orderedFaceAxis actualHistFace02_432 1=2 ∧
    orderedFaceAxis actualHistFace03_432 0=0 ∧ orderedFaceAxis actualHistFace03_432 1=3 ∧
    orderedFaceAxis actualHistFace12_432 0=1 ∧ orderedFaceAxis actualHistFace12_432 1=2 ∧
    orderedFaceAxis actualHistFace13_432 0=1 ∧ orderedFaceAxis actualHistFace13_432 1=3 ∧
    orderedFaceAxis actualHistFace23_432 0=2 ∧ orderedFaceAxis actualHistFace23_432 1=3:=by
  decide

theorem actualOrderedFaceWeightSymm432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)(i j:Fin 4):
    actualHistoryOrderedFaceWeight432 S p i j=actualHistoryOrderedFaceWeight432 S p j i:=by
  unfold actualHistoryOrderedFaceWeight432
  by_cases h:i=j
  · subst j; simp
  · have hn:j≠i:=Ne.symm h
    simp only [h,hn,dif_neg]
    congr 1
    apply Subtype.ext
    simp [actualHistoryPairFace432,Finset.pair_comm]

theorem actualOrderedCurlGramSymm432 (p:HistMomentum)(u v:Fin 4→ℂ)(i j:Fin 4):
    star (actualOrderedPhysicalCurl432 p u i j)*actualOrderedPhysicalCurl432 p v i j=
      star (actualOrderedPhysicalCurl432 p u j i)*actualOrderedPhysicalCurl432 p v j i:=by
  unfold actualOrderedPhysicalCurl432
  simp only [map_sub,map_mul]
  ring

def actualHistorySixFaceGram432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)(u v:Fin 4→ℂ):ℂ:=
  ∑f:HistTwo,actualRegularHentry S p f*
    (star (∑i:Fin 4,histD1 p f i*u i)*(∑i:Fin 4,histD1 p f i*v i))

theorem actualHistorySixFaceGramOrdered432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)(u v:Fin 4→ℂ):
    actualHistorySixFaceGram432 S p u v=actualHistoryOrderedCurvatureGram432 S p u v:=by
  have h01:actualHistoryPairFace432 0 1 (by decide)=actualHistFace01_432:=rfl
  have h02:actualHistoryPairFace432 0 2 (by decide)=actualHistFace02_432:=rfl
  have h03:actualHistoryPairFace432 0 3 (by decide)=actualHistFace03_432:=rfl
  have h12:actualHistoryPairFace432 1 2 (by decide)=actualHistFace12_432:=rfl
  have h13:actualHistoryPairFace432 1 3 (by decide)=actualHistFace13_432:=rfl
  have h23:actualHistoryPairFace432 2 3 (by decide)=actualHistFace23_432:=rfl
  obtain ⟨a01,b01,a02,b02,a03,b03,a12,b12,a13,b13,a23,b23⟩:=actualHistFaceAxesSix432
  unfold actualHistorySixFaceGram432 actualHistoryOrderedCurvatureGram432
  simp_rw [actualHistD1FaceRead432]
  rw [actualHistTwoUniv432]
  simp only [Finset.sum_insert,Finset.sum_singleton,actualHistFace01_432,actualHistFace02_432,
    actualHistFace03_432,actualHistFace12_432,actualHistFace13_432,actualHistFace23_432]
  -- The six sorted physical slots, each appearing twice in the ordered sum.
  simp [Fin.sum_univ_succ,actualHistoryOrderedFaceWeight432,actualHistoryPairFace432,
    actualOrderedPhysicalCurl432,orderedFaceAxis,Finset.pair_comm] <;> ring

theorem actualHistorySignedSixFaceGram432 (S:ActualDiagonalPoleSplit)(h:ActualHistorySignedCoordinate432)
    (hS:ActualHistorySignedSplit432 S h)(p:HistMomentum)(hr:∀i,(p i).im=0)(u v:Fin 4→ℂ):
    actualHistorySixFaceGram432 S (actualHistorySignedMomentum432 h p)
      (actualSignedMomentumAmplitude432 h p u) (actualSignedMomentumAmplitude432 h p v)=
      actualHistorySixFaceGram432 S p u v:=by
  rw [actualHistorySixFaceGramOrdered432,actualHistorySixFaceGramOrdered432,
    actualHistorySignedOrderedGram432 S h hS p hr]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistorySignedSixFaceGram432
