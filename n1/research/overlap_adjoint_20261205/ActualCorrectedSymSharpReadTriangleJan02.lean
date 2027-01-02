import ActualCorrectedSymShapeTriangleJan02
import ActualExplicitMasterNumericReentryJan02
import ActualCorrectedSymSharpWickReadJan02

/-! Direct three-chart shape composition of the actual original
sharp Wick read. P1 is the true Vstar projection, NOT P0.
Free ends and grouped raw-flat ends retain literal numbered tags.
Source-only native candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountablePathReadAgreement432
open ActualPhysicalShapeTriangleJan02
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X1 X2 X3 F1 F2 F3 V1 V2 V3:Paper.GaugeField N)(W1 W2 W3:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rF rV:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (G1 G2 G3:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable {a12 a23 a13:Read→Prop}
variable (hX12:∀e,(∀b∈rX e,a12 b)→X1 e=X2 e)
variable (hF12:∀e,(∀b∈rF e,a12 b)→F1 e=F2 e)
variable (hV12:∀e,(∀b∈rV e,a12 b)→V1 e=V2 e)
variable (hW12:∀e,(∀b∈rC e,a12 b)→W1 e=W2 e)
variable (hG12:ActualCountablePathReadAgreement432 G1 G2 a12)
variable (hX23:∀e,(∀b∈rX e,a23 b)→X2 e=X3 e)
variable (hF23:∀e,(∀b∈rF e,a23 b)→F2 e=F3 e)
variable (hV23:∀e,(∀b∈rV e,a23 b)→V2 e=V3 e)
variable (hW23:∀e,(∀b∈rC e,a23 b)→W2 e=W3 e)
variable (hG23:ActualCountablePathReadAgreement432 G2 G3 a23)
variable (hX13:∀e,(∀b∈rX e,a13 b)→X1 e=X3 e)
variable (hF13:∀e,(∀b∈rF e,a13 b)→F1 e=F3 e)
variable (hV13:∀e,(∀b∈rV e,a13 b)→V1 e=V3 e)
variable (hW13:∀e,(∀b∈rC e,a13 b)→W1 e=W3 e)
variable (hG13:ActualCountablePathReadAgreement432 G1 G3 a13)
variable (hG:ActualPhysicalShapeTriangleJan02 hG12.liftIso hG23.liftIso hG13.liftIso)
local notation "H12" z=>actualCorrectedSymActualSharpWickReadJan02 hs s X1 X2 F1 F2 V1 V2
  W1 W2 cutF cutC η K a rX rF rV rC hX12 hF12 hV12 hW12 G1 G2 hG12 z
local notation "H23" z=>actualCorrectedSymActualSharpWickReadJan02 hs s X2 X3 F2 F3 V2 V3
  W2 W3 cutF cutC η K a rX rF rV rC hX23 hF23 hV23 hW23 G2 G3 hG23 z
local notation "H13" z=>actualCorrectedSymActualSharpWickReadJan02 hs s X1 X3 F1 F3 V1 V3
  W1 W3 cutF cutC η K a rX rF rV rC hX13 hF13 hV13 hW13 G1 G3 hG13 z
theorem actualCorrectedSymSharpReadTriangleJan02(z:ℂ):
    ActualExplicitMasterWickTriangleJan02 (H12 z) (H13 z) (H23 z):=by
  have hKT:=actualCorrectedSymKTTriangleJan02 hs cutF η K a rX s X1 X2 X3 F1 F2 F3 W1 W2 W3 cutC rF rC
    G1 G2 G3 hG12.liftIso hG23.liftIso hG13.liftIso hG z
  have hEp:=actualCorrectedSymParticleTriangleJan02 hs cutF η K a rX s X1 X2 X3 F1 F2 F3 W1 W2 W3 cutC rF rC
    G1 G2 G3 hG12.liftIso hG23.liftIso hG13.liftIso hG z
  have hEh:=actualCorrectedSymHoleTriangleJan02 hs cutF η K a rX s X1 X2 X3 F1 F2 F3 W1 W2 W3 cutC rF rC
    G1 G2 G3 hG12.liftIso hG23.liftIso hG13.liftIso hG z
  have hP:=actualOldHistorySymmetricProjectionTriangleJan02 hs F1 F2 F3 cutF η K a rF 1
  have hV:=actualOldHistorySymmetricProjectionTriangleJan02 hs V1 V2 V3 cutF η K a rV 1
  let SIso:=fun X Y:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s X cutF a rX)
        (actualOldHistoryCurrentS432 s Y cutF a rX))
  have hS:ActualPhysicalShapeTriangleJan02 (SIso X1 X2) (SIso X2 X3) (SIso X1 X3):=by
    intro i j p;rfl
  have hM:=mul (mul (add (refl _) (stationaryC hG hP)) (left hKT)) (AF hS z z z)
  have hMc:=add (refl _) (scale hM (-1) (-1) (-1))
  have hPc:=add (refl _) (scale hV (-1) (-1) (-1))
  -- Each physical raw/flat read has the exact raw structural
  -- lift; the grouped-end coefficient identity is separate.
  have kt12:=actualCorrectedSymKTReadLiftIsoJan02 hs s X1 X2 F1 F2 W1 W2 cutF cutC η K a
    rX rF rC hX12 hF12 hW12 G1 G2 hG12 z
  have ep12:=actualCorrectedSymParticleReadLiftIsoJan02 hs s X1 X2 F1 F2 W1 W2 cutF cutC η K a
    rX rF rC hX12 hF12 hW12 G1 G2 hG12 z
  have eh12:=actualCorrectedSymHoleReadLiftIsoJan02 hs s X1 X2 F1 F2 W1 W2 cutF cutC η K a
    rX rF rC hX12 hF12 hW12 G1 G2 hG12 z
  have v12:=actualOldHistorySymmetricProjectionReadLiftIso432 hs V1 V2 cutF η K a rV 1 hV12
  have f12:=actualOldHistorySymmetricProjectionReadLiftIso432 hs F1 F2 cutF η K a rF 1 hF12
  have kt23:=actualCorrectedSymKTReadLiftIsoJan02 hs s X2 X3 F2 F3 W2 W3 cutF cutC η K a
    rX rF rC hX23 hF23 hW23 G2 G3 hG23 z
  have ep23:=actualCorrectedSymParticleReadLiftIsoJan02 hs s X2 X3 F2 F3 W2 W3 cutF cutC η K a
    rX rF rC hX23 hF23 hW23 G2 G3 hG23 z
  have eh23:=actualCorrectedSymHoleReadLiftIsoJan02 hs s X2 X3 F2 F3 W2 W3 cutF cutC η K a
    rX rF rC hX23 hF23 hW23 G2 G3 hG23 z
  have v23:=actualOldHistorySymmetricProjectionReadLiftIso432 hs V2 V3 cutF η K a rV 1 hV23
  have f23:=actualOldHistorySymmetricProjectionReadLiftIso432 hs F2 F3 cutF η K a rF 1 hF23
  have kt13:=actualCorrectedSymKTReadLiftIsoJan02 hs s X1 X3 F1 F3 W1 W3 cutF cutC η K a
    rX rF rC hX13 hF13 hW13 G1 G3 hG13 z
  have ep13:=actualCorrectedSymParticleReadLiftIsoJan02 hs s X1 X3 F1 F3 W1 W3 cutF cutC η K a
    rX rF rC hX13 hF13 hW13 G1 G3 hG13 z
  have eh13:=actualCorrectedSymHoleReadLiftIsoJan02 hs s X1 X3 F1 F3 W1 W3 cutF cutC η K a
    rX rF rC hX13 hF13 hW13 G1 G3 hG13 z
  have v13:=actualOldHistorySymmetricProjectionReadLiftIso432 hs V1 V3 cutF η K a rV 1 hV13
  have f13:=actualOldHistorySymmetricProjectionReadLiftIso432 hs F1 F3 cutF η K a rF 1 hF13
  -- The exact structural receiver below uses only original
  -- shape maps and the just-established grammar triangles.
  -- No coefficient of any bank appears.
  constructor
  · intro i j p;rfl
  · intro i j p;rfl
  · intro i j p;rfl
  · intro i j p
    simpa [actualCorrectedSymActualSharpWickReadJan02,actualCorrectedSymLiteralSharpWickAgreementJan02,
      ActualCountablePathReadAgreement432.liftIso,v12,v23,v13] using hV i j p
  · intro i j p
    simpa [actualCorrectedSymActualSharpWickReadJan02,actualCorrectedSymLiteralSharpWickAgreementJan02,
      ActualCountablePathReadAgreement432.liftIso,ActualCountablePathReadAgreement432.add,
      ActualCountablePathReadAgreement432.scale,v12,v23,v13] using hPc i j p
  · intro i j p
    simpa [actualCorrectedSymActualSharpWickReadJan02,actualCorrectedSymLiteralSharpWickAgreementJan02,
      actualCorrectedSymActualRawWickReadJan02,actualCorrectedSymLiteralRawWickAgreementJan02,actualBuildPhysicalWickReadAgreement432,
      ActualCountablePathReadAgreement432.internal,actualCorrectedSymLiteralBAgreementJan02,
      ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
      ActualOldColorPathLiftIso432.stationaryC,actualFirstVariableSmoothReadAgreement432,
      ActualCountablePathReadAgreement432.liftIso,kt12,kt23,kt13,f12,f23,f13] using hM i j p
  · intro i j p
    simpa [actualCorrectedSymActualSharpWickReadJan02,actualCorrectedSymLiteralSharpWickAgreementJan02,
      actualCorrectedSymActualRawWickReadJan02,actualCorrectedSymLiteralRawWickAgreementJan02,actualBuildPhysicalWickReadAgreement432,
      ActualCountablePathReadAgreement432.internal,actualCorrectedSymLiteralBAgreementJan02,
      ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
      ActualOldColorPathLiftIso432.stationaryC,actualFirstVariableSmoothReadAgreement432,
      ActualCountablePathReadAgreement432.liftIso,ActualCountablePathReadAgreement432.add,
      ActualCountablePathReadAgreement432.scale,kt12,kt23,kt13,f12,f23,f13] using hMc i j p
  · intro i j p
    cases p with
    | inl p=>rfl
    | inr p=>
      apply congrArg Sum.inr
      simpa [actualCorrectedSymActualSharpWickReadJan02,actualCorrectedSymLiteralSharpWickAgreementJan02,
        actualOldGroupedEndReadAgreement432,ActualCountablePathReadAgreement432.add,
        ActualCountablePathReadAgreement432.liftIso,ep12,ep23,ep13] using hEp i j p
  · intro i j p
    cases p with
    | inl p=>rfl
    | inr p=>
      apply congrArg Sum.inr
      simpa [actualCorrectedSymActualSharpWickReadJan02,actualCorrectedSymLiteralSharpWickAgreementJan02,
        actualOldGroupedEndReadAgreement432,ActualCountablePathReadAgreement432.add,
        ActualCountablePathReadAgreement432.liftIso,eh12,eh23,eh13] using hEh i j p

end
end Step17Source.Occupied.Marked
