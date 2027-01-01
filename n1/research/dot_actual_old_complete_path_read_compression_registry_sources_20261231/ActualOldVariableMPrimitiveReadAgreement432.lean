import ActualFirstVariableSameXBank432

/-! Actual variable-order old first primitive path locality.
Every numerical link read below is the literal Paper physical
path read before callback/centered reindex. Retain both joined
and canonical routes of grouped differences. No locality from
an already collapsed signed matrix. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {N M:ℕ+}{Read:Type}

theorem actualOccupiedPaperTransportReads432
    (U V:Paper.GaugeField N)(x:Paper.Lattice N)(p:List Step)
    (h:∀e∈actualOccupiedPaperReadList x p,U e=V e):
    actualOccupiedPaperTransport U x p=actualOccupiedPaperTransport V x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have he:=h (actualOccupiedPaperPositiveRead x s) (by simp [actualOccupiedPaperReadList])
    have ht:=ih (actualOccupiedPaperEnd x s)
      (fun e he=>h e (by simp [actualOccupiedPaperReadList,he]))
    cases s with
    | inl j=>
      change U (x,j)=V (x,j) at he
      simp only [actualOccupiedPaperTransport,he,ht]
    | inr j=>
      change U (x-Paper.unitStep j,j)=V (x-Paper.unitStep j,j) at he
      simp only [actualOccupiedPaperTransport,he,ht]

theorem actualBandCappedDifferenceReads432
    (U V:Paper.GaugeField N)(x:Paper.Lattice N)(η K:ℝ)(p:ActualOccupiedTwoBandPaths)
    (h:∀e∈actualBandGroupedReadList x p,U e=V e):
    actualBandCappedDifference U x η K p=actualBandCappedDifference V x η K p:=by
  have hj:=actualOccupiedPaperTransportReads432 U V x (actualBandJoinedRoute p)
    (fun e he=>h e (by unfold actualBandGroupedReadList; exact List.mem_append.mpr (Or.inl he)))
  have hc:=actualOccupiedPaperTransportReads432 U V x (actualBandComparisonRoute p)
    (fun e he=>h e (by unfold actualBandGroupedReadList; exact List.mem_append.mpr (Or.inr he)))
  unfold actualBandCappedDifference actualBandColorDifference
  rw [hj,hc]

theorem actualFirstVariableSmoothCoeffReads432
    (L m:ℕ)(U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
    (x:SpinSite N)(y:SpinSite M)(p:ActualFirstVariablePathChoice L m)
    (h:∀e∈actualOccupiedPaperReadList x.1 (actualFirstVariableRoute L m p),U e=V e):
    (actualFirstVariableSmoothColorColumnBank L m U cut readMap stride a).coeff x y p=
    (actualFirstVariableSmoothColorColumnBank L m V cut readMap stride a).coeff x y p:=by
  have hp:=actualOccupiedPaperTransportReads432 U V x.1 _ h
  simp only [actualFirstVariableSmoothColorColumnBank]
  rw [hp]

theorem actualFirstVariableBandBlockReads432
    (W m:ℕ)(hW:0<W)(U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (x y:SpinSite N)(p:ActualOccupiedFourierPath)
    (h:∀e∈actualOccupiedPaperReadList x.1 (actualOccupiedOrderedRoute p.1 p.2),U e=V e):
    actualFirstVariableBandBlockCoeff W hW m U cut x y p=
      actualFirstVariableBandBlockCoeff W hW m V cut x y p:=by
  have hp:=actualOccupiedPaperTransportReads432 U V x.1 _ h
  unfold actualFirstVariableBandBlockCoeff
  rw [hp]

theorem actualFirstVariableBandErrorReads432
    (W m:ℕ)(hW:0<W)(U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K:ℝ)(x y:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4)
    (h:∀e∈actualBandGroupedReadList x.1 p.1,U e=V e):
    actualFirstVariableBandBlockErrorCoeff W hW m U cut η K x y p=
      actualFirstVariableBandBlockErrorCoeff W hW m V cut η K x y p:=by
  unfold actualFirstVariableBandBlockErrorCoeff
  rw [actualBandCappedDifferenceReads432 U V x.1 η K p.1 h]

theorem actualFirstVariableCorrectorReads432
    (L m:ℕ)(hL:0<L)(ζ:ℂ)(U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (i j:SpinCompression N M)(p:LiftVector)
    (h:∀e∈actualOccupiedPaperReadList (actualSpinCompressionFineSite L i)
      (canonicalRoute (actualSpinCompressionLift L hL i j p)),U e=V e):
    (actualFirstVariableCompressionCorrectorBank L m hL ζ U cut readMap a).coeff i j p=
    (actualFirstVariableCompressionCorrectorBank L m hL ζ V cut readMap a).coeff i j p:=by
  have hp:=actualOccupiedPaperTransportReads432 U V _ _ h
  simp only [actualFirstVariableCompressionCorrectorBank]
  rw [hp]

theorem actualFirstVariableParticleEndReads432
    (L m:ℕ)(hL:0<L)(U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (i:SpinSite M)(j:SpinSite N)(p:LiftVector)
    (h:∀e∈actualOccupiedPaperReadList (actualSmoothRoot L i.1)
      (canonicalRoute (actualFreeEndLift L hL j p true)),U e=V e):
    (actualFirstVariableFreeParticleEndBank L m hL U cut readMap a).coeff i j p=
    (actualFirstVariableFreeParticleEndBank L m hL V cut readMap a).coeff i j p:=by
  have hp:=actualOccupiedPaperTransportReads432 U V _ _ h
  simp only [actualFirstVariableFreeParticleEndBank]
  rw [hp]

theorem actualFirstVariableHoleEndReads432
    (L m:ℕ)(hL:0<L)(U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
    (i:SpinSite N)(j:SpinSite M)(p:LiftVector)
    (h:∀e∈actualOccupiedPaperReadList i.1
      (canonicalRoute (actualFreeEndLift L hL i p false)),U e=V e):
    (actualFirstVariableFreeHoleEndBank L m hL U cut readMap a).coeff i j p=
    (actualFirstVariableFreeHoleEndBank L m hL V cut readMap a).coeff i j p:=by
  have hp:=actualOccupiedPaperTransportReads432 U V _ _ h
  simp only [actualFirstVariableFreeHoleEndBank]
  rw [hp]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOccupiedPaperTransportReads432
#print axioms Step17Source.Occupied.Marked.actualBandCappedDifferenceReads432
#print axioms Step17Source.Occupied.Marked.actualFirstVariableCorrectorReads432
