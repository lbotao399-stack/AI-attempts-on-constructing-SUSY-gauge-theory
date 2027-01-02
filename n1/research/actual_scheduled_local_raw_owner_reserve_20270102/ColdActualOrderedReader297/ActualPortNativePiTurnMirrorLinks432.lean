import ActualPortNativeProperMirrorPlane432
import ActualPortTargetMirrorGeometry432
import ActualPortTargetProperShapeGauge432
/-! Same actual signed raw link pull for proper half-site turn and
time-axis reflection. They commute as actual group actions, including
the reversed temporal link and its displaced base. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.Lattice MeasureTheory
noncomputable section
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
set_option maxHeartbeats 500000
variable {N:Side}

theorem actualPortNativePiTurnSignedCommute432:
    (actualPortNativeMirrorTurn432 (0:Cover)).s * Signed.mirror (3:Axis)=
    Signed.mirror (3:Axis) * (actualPortNativeMirrorTurn432 (0:Cover)).s:=by
  apply Signed.ext
  · rfl
  · funext i
    fin_cases i <;> rfl

theorem actualPortNativePiTurnMirrorLinks432(U:Bkg (More N)):
    stir inert (actualPortNativeMirrorTurn432 (0:Cover)) (YM.CF.Fixed.reflConfig N 3 U)=
      YM.CF.Fixed.reflConfig N 3 (stir inert (actualPortNativeMirrorTurn432 (0:Cover)) U):=by
  rw [actualPortNativeShapeStirPull432,actualPortNativeShapeStirPull432]
  have hz: wrap (More N) (2 • (actualPortNativeMirrorTurn432 (0:Cover)).t)=0:=by
    change wrap (More N) (2 • (0:Cover))=0
    simp
  simp only [hz]
  change pull (actualPortNativeMirrorTurn432 (0:Cover)).s 0
      (pull (Signed.mirror (3:Axis)) 0 U)=
      pull (Signed.mirror (3:Axis)) 0
      (pull (actualPortNativeMirrorTurn432 (0:Cover)).s 0 U)
  rw [pull_pull,pull_pull,actualPortNativePiTurnSignedCommute432]
  simp [affine,Signed.act_zero]
theorem actualPortTargetPiTurnMirrorLinks432(V:TargetNativeGaugeField (N*2)):
    actualPortTargetProperShapeGauge432 N (actualPortNativeMirrorTurn432 (0:Cover)) (actualPortTargetMirrorLinks432 3 V)=
      actualPortTargetMirrorLinks432 3 (actualPortTargetProperShapeGauge432 N (actualPortNativeMirrorTurn432 (0:Cover)) V):=by
  obtain ⟨U,rfl⟩:∃U:Bkg (More N),actualPortNativeGaugeField432 U=V:=
    ⟨(actualPortGaugeMeasurableEquiv432 (N*2)).symm V,(actualPortGaugeMeasurableEquiv432 (N*2)).apply_symm_apply V⟩
  rw [←actualPortTargetMirrorLinksExact432,actualPortTargetShapeGaugeNative432,
    actualPortTargetShapeGaugeNative432,←actualPortTargetMirrorLinksExact432,
    actualPortNativePiTurnMirrorLinks432]
end
end Paper
#print axioms Paper.actualPortNativePiTurnSignedCommute432
#print axioms Paper.actualPortNativePiTurnMirrorLinks432

#print axioms Paper.actualPortTargetPiTurnMirrorLinks432
