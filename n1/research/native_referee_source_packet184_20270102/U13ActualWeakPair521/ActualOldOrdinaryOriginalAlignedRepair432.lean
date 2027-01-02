import ActualOldOrdinaryOriginalCompatibleRepairLocal432
import ActualOldOrdinaryOriginalShiftedConfig432
import ActualOldNativeRelativeCopyWeakBridge432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualRepairClippedField851 XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeQuaternionChord851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix
set_option maxHeartbeats 600000
variable {N M:ℕ}[NeZero N][NeZero M]

def actualOldOrdinaryOriginalAlignedFine432 (L:ℕ)(Ustar:Config M)(V Vstar:Config N)
    (F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)(d:ℝ)(χ:ℝ→ℝ):Config N :=
  gaugeFrame (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F)
    (clippedField (gaugeFrame (fun x=>(actualOldOrdinaryOriginalAuxiliaryUndoFrame432 Vstar F x)⁻¹) Vstar)
      (centeredReplica L Ustar) d χ)

def actualOldOrdinaryOriginalRelativeTree432 (V Vstar:Config N)(F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)(x:Site N):SU2 :=
  actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F x *
    (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 Vstar F x)⁻¹

theorem actualOldOrdinaryOriginalAlignedFineExact432 (L:ℕ)(Ustar:Config M)(V Vstar:Config N)
    (F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)(d:ℝ)(χ:ℝ→ℝ):
    actualOldOrdinaryOriginalAlignedFine432 L Ustar V Vstar F d χ =
      gaugeFrame (actualOldOrdinaryOriginalRelativeTree432 V Vstar F)
       (repairedFine L Ustar Vstar (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 Vstar F) d χ):=by
  funext e
  unfold actualOldOrdinaryOriginalAlignedFine432 actualOldOrdinaryOriginalRelativeTree432 repairedFine gaugeFrame
  group

theorem actualOldOrdinaryOriginalRelativeTreeRoot432 (V Vstar:Config N)(F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)
    (x:Site N)(hx:F.root x=x):actualOldOrdinaryOriginalRelativeTree432 V Vstar F x=1:=by
  unfold actualOldOrdinaryOriginalRelativeTree432
  rw [actualOldOrdinaryOriginalAuxiliaryUndoFrameRoot432 V F x hx,
    actualOldOrdinaryOriginalAuxiliaryUndoFrameRoot432 Vstar F x hx]
  simp

theorem actualOldOrdinaryOriginalAlignedLinkCap432 (L:ℕ)(Ustar:Config M)(V Vstar:Config N)
    (F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)(d:ℝ)(hd:0≤d)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)(l:Link N):
    actualOldNativeRelativeChord432 (actualOldOrdinaryOriginalAlignedFine432 L Ustar V Vstar F d χ l)
      (repairedFine L Ustar V (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F) d χ l)≤4*d :=by
  let R:Config N:=centeredReplica L Ustar
  let A:=gaugeFrame (fun x=>(actualOldOrdinaryOriginalAuxiliaryUndoFrame432 Vstar F x)⁻¹) Vstar
  let B:=gaugeFrame (fun x=>(actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F x)⁻¹) V
  let a:=clippedField A R d χ l
  let b:=clippedField B R d χ l
  change actualOldNativeRelativeChord432
    (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F l.1*a*
      (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F (advance l.1 l.2))⁻¹)
    (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F l.1*b*
      (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F (advance l.1 l.2))⁻¹)≤4*d
  rw [actualOldNativeRelativeChordEndpointGauge432]
  unfold actualOldNativeRelativeChord432
  have ha:chord (a*(R l)⁻¹)≤2*d:=clippedFieldRelative A R d hd χ hχ l
  have hb:chord (b*(R l)⁻¹)≤2*d:=clippedFieldRelative B R d hd χ hχ l
  have h:=nativeChordMul (a*(R l)⁻¹) (R l*b⁻¹)
  have he:(a*(R l)⁻¹)*(R l*b⁻¹)=a*b⁻¹:=by group
  have hf:R l*b⁻¹=(b*(R l)⁻¹)⁻¹:=by group
  rw [he,hf,chordInv] at h
  linarith

theorem actualOldOrdinaryOriginalAlignedShiftedLinkCap432 (L:ℕ)(Ustar:Config M)(V Vstar:Config N)
    (F:ActualOldOrdinaryOriginalAuxiliaryForest432 N)(d:ℝ)(hd:0≤d)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (c:Fin 4→ZMod N)(l:(Fin 4→ZMod N)×Fin 4):
    actualOldNativeRelativeChord432
      (actualOldOrdinaryOriginalTupleField432 (actualOldOrdinaryOriginalShiftConfig432 c
         (actualOldOrdinaryOriginalAlignedFine432 L Ustar V Vstar F d χ)) l)
      (actualOldOrdinaryOriginalTupleField432 (actualOldOrdinaryOriginalShiftConfig432 c
         (repairedFine L Ustar V (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F) d χ)) l)≤4*d :=by
  rw [actualOldOrdinaryOriginalShiftConfigTuple432,actualOldOrdinaryOriginalShiftConfigTuple432]
  change actualOldNativeRelativeChord432
    (actualOldOrdinaryOriginalAlignedFine432 L Ustar V Vstar F d χ (fromNativeSite (l.1-c),l.2))
    (repairedFine L Ustar V (actualOldOrdinaryOriginalAuxiliaryUndoFrame432 V F) d χ
      (fromNativeSite (l.1-c),l.2))≤4*d
  exact actualOldOrdinaryOriginalAlignedLinkCap432 L Ustar V Vstar F d hd χ hχ _
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAlignedFineExact432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalRelativeTreeRoot432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAlignedLinkCap432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAlignedShiftedLinkCap432
