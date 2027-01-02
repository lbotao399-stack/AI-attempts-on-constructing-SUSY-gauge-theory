import ActualExplicitFixedSymmetricRegionJan02
import ActualOldHistorySymmetricBandShapeSquare432
import ActualOldHistorySymmetricBandReadLiftIso432
import ActualExplicitStationaryPhysicalReadJan02
import ActualOldHistoryLiteralWholeCompressionRead432

/-! The real region swap changes the READ MAP as well as the
filled field. Preserve the actual signed cumulative path grammar,
all H/spin/series labels and previous explicit graph. Extend
the literal tracked same-read-map square to the four actual
(newest/older × master/physical) read maps; never identify
old and new complete read lists. Source-only pending replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualOldPathShapeSquare432
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.ExplicitStationaryPhysicalReadJan02
open ActualCountablePathReadAgreement432
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)
variable (U1 U2 U3 U4:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K a:ℝ)
variable (r1 r2 r3 r4:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)

theorem actualExplicitUnsymRegionalSquareJan02:
    ActualOldPathShapeSquare432
      (actualOldHistoryUnsymSignIso432 hs U1 U2 cut η K a r1 r2 stride)
      (actualOldHistoryUnsymSignIso432 hs U1 U3 cut η K a r1 r3 stride)
      (actualOldHistoryUnsymSignIso432 hs U2 U4 cut η K a r2 r4 stride)
      (actualOldHistoryUnsymSignIso432 hs U3 U4 cut η K a r3 r4 stride):=by
  let T:=fun (U V:Paper.GaugeField N) rU rV=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryBandTransportBank432 hs U cut rU stride a)
        (actualOldHistoryBandTransportBank432 hs V cut rV stride a))
  let E:=fun (U V:Paper.GaugeField N) rU rV=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryBandErrorBank432 hs U cut η K rU stride a)
        (actualOldHistoryBandErrorBank432 hs V cut η K rV stride a))
  have hT:ActualOldPathShapeSquare432 (T U1 U2 r1 r2) (T U1 U3 r1 r3)
      (T U2 U4 r2 r4) (T U3 U4 r3 r4):=by intro i j p; rfl
  have hE:ActualOldPathShapeSquare432 (E U1 U2 r1 r2) (E U1 U3 r1 r3)
      (E U2 U4 r2 r4) (E U3 U4 r3 r4):=by intro i j p; rfl
  exact mul hT (series (fun n=>pow hE n) actualBandBinomialCoefficient
    actualBandBinomialCoefficient actualBandBinomialCoefficient actualBandBinomialCoefficient)

theorem actualExplicitSignedRegionalSquareJan02(h:ActualStationaryHChannel):
    ActualOldPathShapeSquare432
      (actualOldHistorySignedFullSignSummandIso432 hs U1 U2 cut η K a r1 r2 stride h)
      (actualOldHistorySignedFullSignSummandIso432 hs U1 U3 cut η K a r1 r3 stride h)
      (actualOldHistorySignedFullSignSummandIso432 hs U2 U4 cut η K a r2 r4 stride h)
      (actualOldHistorySignedFullSignSummandIso432 hs U3 U4 cut η K a r3 r4 stride h):=by
  let t:Paper.Lattice N:=0
  let c:=actualOldHistorySignedAxisParity432 h
  let hi:=actualExplicitUnsymRegionalSquareJan02 hs
    (actualStationaryHPullField h t U1) (actualStationaryHPullField h t U2)
    (actualStationaryHPullField h t U3) (actualStationaryHPullField h t U4)
    (actualOldSignedPhysicalPulledCut432 h t cut) η K a
    (r1∘actualStationaryHPositiveRead h t) (r2∘actualStationaryHPositiveRead h t)
    (r3∘actualStationaryHPositiveRead h t) (r4∘actualStationaryHPositiveRead h t) stride
  exact scale (spinSpatial hi h t) c c c c

theorem actualExplicitAxisRegionalSquareJan02:
    ActualOldPathShapeSquare432
      (actualOldHistoryAxisFullSignAverageIso432 hs U1 U2 cut η K a r1 r2 stride)
      (actualOldHistoryAxisFullSignAverageIso432 hs U1 U3 cut η K a r1 r3 stride)
      (actualOldHistoryAxisFullSignAverageIso432 hs U2 U4 cut η K a r2 r4 stride)
      (actualOldHistoryAxisFullSignAverageIso432 hs U3 U4 cut η K a r3 r4 stride):=by
  intro i j p
  exact congrArg (fun q=>⟨p.1,q⟩)
    (actualExplicitSignedRegionalSquareJan02 hs U1 U2 U3 U4 cut η K a r1 r2 r3 r4
      stride p.1 i j p.2)

theorem actualExplicitCumulativeSignRegionalSquareJan02:
    ActualOldPathShapeSquare432
      (actualOldHistorySymLiteralCumulativeSignIso432 hs U1 U2 cut η K a r1 r2 stride)
      (actualOldHistorySymLiteralCumulativeSignIso432 hs U1 U3 cut η K a r1 r3 stride)
      (actualOldHistorySymLiteralCumulativeSignIso432 hs U2 U4 cut η K a r2 r4 stride)
      (actualOldHistorySymLiteralCumulativeSignIso432 hs U3 U4 cut η K a r3 r4 stride):=by
  let h:=actualExplicitAxisRegionalSquareJan02 hs U1 U2 U3 U4 cut η K a r1 r2 r3 r4 stride
  exact scale (spinRealityAverage (scale (add h (adj h)) (1/2) (1/2) (1/2) (1/2)))
    (1/2) (1/2) (1/2) (1/2)

theorem actualExplicitProjectionRegionalSquareJan02:
    ActualOldPathShapeSquare432
      (actualOldHistorySymmetricProjectionIso432 hs U1 U2 cut η K a r1 r2 stride)
      (actualOldHistorySymmetricProjectionIso432 hs U1 U3 cut η K a r1 r3 stride)
      (actualOldHistorySymmetricProjectionIso432 hs U2 U4 cut η K a r2 r4 stride)
      (actualOldHistorySymmetricProjectionIso432 hs U3 U4 cut η K a r3 r4 stride):=by
  let h:=actualExplicitAxisRegionalSquareJan02 hs U1 U2 U3 U4 cut η K a r1 r2 r3 r4 stride
  exact scale (add (refl _) (spinRealityAverage (scale (add h (adj h))
    (1/2) (1/2) (1/2) (1/2)))) (1/2) (1/2) (1/2) (1/2)

variable (prior:ExplicitGraphState N)(s:ActualSmoothOccupiedStep)
local notation "B" U r=>explicitIncomingBank prior s U cut r a
local notation "bIso" U V rU rV=>
  explicitIncomingLiftIso prior s U V cut rU rV a

theorem actualExplicitIncomingRegionalSquareJan02:
    ActualOldPathShapeSquare432
      (bIso U1 U2 r1 r2) (bIso U1 U3 r1 r3) (bIso U2 U4 r2 r4) (bIso U3 U4 r3 r4):=by
  cases prior <;> intro i j p <;> rfl

theorem actualExplicitGraphRegionalSquareJan02:
    ActualOldPathShapeSquare432
      ((bIso U1 U2 r1 r2).stationaryC
        (actualOldHistorySymmetricProjectionIso432 hs U1 U2 cut η K a r1 r2 stride))
      ((bIso U1 U3 r1 r3).stationaryC
        (actualOldHistorySymmetricProjectionIso432 hs U1 U3 cut η K a r1 r3 stride))
      ((bIso U2 U4 r2 r4).stationaryC
        (actualOldHistorySymmetricProjectionIso432 hs U2 U4 cut η K a r2 r4 stride))
      ((bIso U3 U4 r3 r4).stationaryC
        (actualOldHistorySymmetricProjectionIso432 hs U3 U4 cut η K a r3 r4 stride)):=
  stationaryC (actualExplicitIncomingRegionalSquareJan02 U1 U2 U3 U4 cut a r1 r2 r3 r4 prior s)
    (actualExplicitProjectionRegionalSquareJan02 hs U1 U2 U3 U4 cut η K a r1 r2 r3 r4 stride)

section SameStage
variable (U V:Paper.GaugeField N)(r:(Paper.Lattice N×Fin 4)→List Read)
variable {agree:Read→Prop}
variable (hr:∀e,(∀b∈r e,agree b)→U e=V e)

/-- The actual same stage reads are preserved exactly. The
distinct old/new stage maps are never compared for read equality. -/
def actualExplicitRegionalSignReadJan02:
    ActualCountablePathReadAgreement432
      (actualOldHistorySymLiteralCumulativeSignPart432 hs U cut η K r stride a)
      (actualOldHistorySymLiteralCumulativeSignPart432 hs V cut η K r stride a) agree:=
  (actualOldHistorySymmetricFullSignReadAgreement432 U V cut r stride a hr hs η K).scale (1/2)

theorem actualExplicitRegionalSignReadShapeJan02:
    (actualExplicitRegionalSignReadJan02 hs cut η K a stride U V r hr).liftIso=
      actualOldHistorySymLiteralCumulativeSignIso432 hs U V cut η K a r r stride:=by
  simp [actualExplicitRegionalSignReadJan02,actualOldHistorySymmetricFullSignReadAgreement432,
    actualOldHistorySymLiteralCumulativeSignIso432,actualOldHistorySymmetricFullSignIso432,
    actualOldHistoryAxisFullSignReadLiftIso432]

theorem actualExplicitIncomingReadShapeJan02 (i j:SpinSite N)
    (p:(explicitIncomingBank prior s U cut r a).Path i j):
    (explicitIncomingBankRead U V r hr prior s cut a).shape i j p=
      (explicitIncomingLiftIso prior s U V cut r r a).shape i j p:=by
  cases prior with
  | none=>exact Empty.elim p
  | some g=>
    cases p with
    | inl p=>rcases p with ⟨t,k,q⟩;rfl
    | inr p=>rcases p with ⟨t,k,q⟩;rfl

/-- Actual signed prior graph C=(1−P)GP at one fixed region
stage. This is its ordinary literal read constructor. -/
def actualExplicitRegionalGraphReadJan02:=
  (explicitIncomingBankRead U V r hr prior s cut a).actualHistoryLiteralStationaryC
    (actualOldHistorySymmetricProjectionReadAgreement432 U V cut r stride a hr hs η K)

theorem actualExplicitRegionalGraphReadIsoJan02:
    (actualExplicitRegionalGraphReadJan02 hs cut η K a stride prior s U V r hr).liftIso=
      (explicitIncomingLiftIso prior s U V cut r r a).stationaryC
        (actualOldHistorySymmetricProjectionIso432 hs U V cut η K a r r stride):=by
  have hG:(explicitIncomingBankRead U V r hr prior s cut a).liftIso=
      explicitIncomingLiftIso prior s U V cut r r a:=by
    congr 1
    funext i j
    ext p
    exact actualExplicitIncomingReadShapeJan02 cut a prior s U V r hr i j p
  have hP:=actualOldHistorySymmetricProjectionReadLiftIso432 hs U V cut η K a r stride hr
  simp [actualExplicitRegionalGraphReadJan02,
    ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
    ActualOldColorPathLiftIso432.stationaryC,hG,hP,
    ActualCountablePathReadAgreement432.liftIso]

end SameStage
end Step17Source.Occupied.Marked
