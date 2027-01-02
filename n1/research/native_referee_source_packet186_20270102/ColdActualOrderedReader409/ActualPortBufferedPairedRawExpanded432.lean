import ActualPortBufferedOppositeFine432
import ActualBufferedOppositePlaneRaw432
import ActualPortBufferedDiagonalPhysicalCore432
import ActualPortBufferedPastBandGeometry432
/-! True whole original paired terminal mark on diagonal raw U,
with the actual opposite-plane AP chord exactly once. Literal same
target reflected link field and IsMirror on canonical extracted
past mark. This is a pointwise operator identity, not expectation
factorization or a fitted discrepancy. -/
namespace Paper
open YM YM.CF YM.CF.Pastry YM.CF.Buffered YM.CF.Scroll YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.CF.Rush YM.Lattice YM.CF.Reflect Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
local instance : MeasurableSpace TargetMatrixSU2:=borel _
local instance : BorelSpace TargetMatrixSU2:=⟨rfl⟩
variable {m B:Side}
local notation "N" => CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
theorem actualPortBufferedPairedRawExpanded432(X:Sheen m B)(f g:Mark N){b c:Bool}{w:ℕ}
    (hw:2≤w)(hf:AtSupport b (band N 3 ((CSide m B).val:ℤ) w) f)
    (hg:AtSupport c (band N 3 ((CSide m B).val:ℤ) w) g)(U:Bkg (More N))
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let d:Site N:=fun _=>(((CSide m B).val/2:ℕ):ZMod (CSide m B).val)
    Reflect.chord b • (theta (prepU (plane 3 ((CSide m B).val:ℤ)) (YM.CF.Fixed.pinSpin 3) inert N)
      (f (stir inert (plane 3 ((CSide m B).val:ℤ)) U,stir inert (plane 3 ((CSide m B).val:ℤ)) U))*g (U,U))=
      actualPortBufferedPhysicalAntiReader432 X d
        (θ (actualPortBufferedDiagonalPhysicalMark432 X d f
          (actualPortTargetMirrorLinks432 3 (actualPortNativeGaugeField432 U)))*
          actualPortBufferedDiagonalPhysicalMark432 X d g (actualPortNativeGaugeField432 U)):=by
  intro d
  let V:=YM.CF.Fixed.reflConfig N 3 U
  have hv:stir inert (plane 3 ((CSide m B).val:ℤ)) U=V:=actualBufferedOppositePlaneRaw432 N 3 U
  have hU:(actualPortGaugeMeasurableEquiv432 (N*2)).symm (actualPortNativeGaugeField432 U)=U:=by
    exact (actualPortGaugeMeasurableEquiv432 (N*2)).symm_apply_apply U
  have hV:(actualPortGaugeMeasurableEquiv432 (N*2)).symm
      (actualPortTargetMirrorLinks432 3 (actualPortNativeGaugeField432 U))=V:=by
    rw [←actualPortTargetMirrorLinksExact432 N 3 U]
    exact (actualPortGaugeMeasurableEquiv432 (N*2)).symm_apply_apply V
  have ha:=actualPortBufferedOppositeFine432 X (f (V,V)) (hf.allV _) (fun i hi=>actualPortBufferedPastBandMode432 hw i hi) h
  dsimp only at ha
  have hb:=actualPortBufferedPhysicalReaderReentry432 X d (g (U,U)) (hg.allV _)
  rw [actualPortBufferedPhysicalReaderMul432]
  unfold actualPortBufferedDiagonalPhysicalMark432
  rw [hU,hV,hb,←ha]
  unfold Reed.reverseW
  rw [hv,smul_mul_assoc]
end
end Paper
#print axioms Paper.actualPortBufferedPairedRawExpanded432
