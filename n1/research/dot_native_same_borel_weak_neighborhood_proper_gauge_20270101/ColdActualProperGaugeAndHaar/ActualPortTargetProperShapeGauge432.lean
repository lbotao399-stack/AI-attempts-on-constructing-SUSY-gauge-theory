import ActualPortNativeProperShape432
import ActualPortWilsonWeightLight432
import ActualPaperSmoothRadiusCutoffLight432
import ActualPortTargetGaugeMeasurableEquiv432
import YM.Wilson.Symmetry
/-! True original signed shape pull preserves fixed smooth target
Wilson weight, using actual face reindex and inversion/conjugation
class function. Actual doubled target matrix Haar is transported
through its native measurable equivalence and literal prior_pull.
No mark covariance or auxiliary fit asserted. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.SU YM.Lattice YM.Wilson Matrix MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩

theorem actualPortNativeSmoothCutoffInv432(r:ℝ)(k:E):
    actualPaperSmoothRadiusCutoff432 r (actualPortSU2MatrixEquiv432 k⁻¹)=
      actualPaperSmoothRadiusCutoff432 r (actualPortSU2MatrixEquiv432 k):=by
  unfold actualPaperSmoothRadiusCutoff432
  rw [actualPortSU2MatrixValue432,actualPortSU2MatrixValue432]
  have h:=SU.group.price_inv k
  change 1-(fund k⁻¹).trace.re/2=1-(fund k).trace.re/2 at h
  congr 1 <;> linarith

theorem actualPortNativeSmoothCutoffConj432(r:ℝ)(k g:E):
    actualPaperSmoothRadiusCutoff432 r (actualPortSU2MatrixEquiv432 (g*k*g⁻¹))=
      actualPaperSmoothRadiusCutoff432 r (actualPortSU2MatrixEquiv432 k):=by
  unfold actualPaperSmoothRadiusCutoff432
  rw [actualPortSU2MatrixValue432,actualPortSU2MatrixValue432]
  have h:=SU.group.price_conj g k
  change 1-(fund (g*k*g⁻¹)).trace.re/2=1-(fund k).trace.re/2 at h
  congr 1 <;> linarith

theorem actualPortNativeShapeCutoffProd432 {N:Side}(r:ℝ)(U:Config SU.group N)(s:Signed)(t:Site N):
    (∏p:Face (ZMod N.val),actualPaperSmoothRadiusCutoff432 r (actualPortSU2MatrixEquiv432 (faceValue (pull s t U) p)))=
      ∏p:Face (ZMod N.val),actualPaperSmoothRadiusCutoff432 r (actualPortSU2MatrixEquiv432 (faceValue U p)):=by
  simp only [Face.send_price U _ s t (fun k=>actualPaperSmoothRadiusCutoff432 r (actualPortSU2MatrixEquiv432 k))
    (actualPortNativeSmoothCutoffInv432 r) (actualPortNativeSmoothCutoffConj432 r)]
  let e:Equiv.Perm (Face (ZMod N.val)):=Equiv.ofBijective (Face.send s t)
    ⟨Face.injective_send s t,(Finite.injective_iff_surjective).mp (Face.injective_send s t)⟩
  exact Equiv.prod_comp e fun p=>actualPaperSmoothRadiusCutoff432 r (actualPortSU2MatrixEquiv432 (faceValue U p))

theorem actualPortNativeShapeStirPull432 {N:Side}(a:Shape)(U:Bkg (More N)):
    stir inert a U=pull a.s (wrap (More N) (2 • a.t)) U:=rfl

theorem actualPortTargetShapeWilsonWeight432 {N:Side}(a:Shape)(U:Bkg (More N))(β r:ℝ):
    actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r)
      (actualPortNativeGaugeField432 (stir inert a U))=
      actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 r) (actualPortNativeGaugeField432 U):=by
  rw [actualPortNativeShapeStirPull432,actualPortNativeWilsonWeight432,actualPortNativeWilsonWeight432,
    Wilson.bare_pull,actualPortNativeShapeCutoffProd432]

def actualPortTargetProperShapeGauge432(N:Side)(a:Shape)(V:TargetNativeGaugeField (N*2)):
    TargetNativeGaugeField (N*2):=
  actualPortNativeGaugeField432 (stir inert a ((actualPortGaugeMeasurableEquiv432 (N*2)).symm V))

theorem actualPortTargetShapeGaugeNative432(N:Side)(a:Shape)(U:Bkg (More N)):
    actualPortTargetProperShapeGauge432 N a (actualPortNativeGaugeField432 U)=
      actualPortNativeGaugeField432 (stir inert a U):=by
  unfold actualPortTargetProperShapeGauge432
  have he:(actualPortGaugeMeasurableEquiv432 (N*2)).symm (actualPortNativeGaugeField432 U)=U:=
    (actualPortGaugeMeasurableEquiv432 (N*2)).symm_apply_apply U
  rw [he]

theorem actualPortTargetShapeGaugeHaar432(N:Side)(a:Shape):
    MeasurePreserving (actualPortTargetProperShapeGauge432 N a)
      (actualPortTargetGaugeMeasureLight432 (N*2)) (actualPortTargetGaugeMeasureLight432 (N*2)):=by
  let E:=actualPortGaugeMeasurableEquiv432 (N*2)
  let P:=Wilson.prior SU.group (N*2)
  let Q:=actualPortTargetGaugeMeasureLight432 (N*2)
  let f:=actualPortTargetProperShapeGauge432 N a
  let g:=pull (K:=SU.group.El) a.s (wrap (N*2) (2 • a.t))
  have hE:MeasurePreserving E P Q:=actualPortSU2ProductHaarLight432 (N*2)
  have hg:MeasurePreserving g P P:=Wilson.prior_pull a.s _
  have hf:f=E∘g∘E.symm:=by
    funext V
    rfl
  have hfm:Measurable f:=by rw [hf];exact E.measurable.comp (hg.measurable.comp E.symm.measurable)
  refine ⟨hfm,?_⟩
  change Measure.map f Q=Q
  rw [←hE.map_eq,Measure.map_map hfm E.measurable]
  have hcomp:f∘E=E∘g:=by funext U; rw [hf]; simp
  rw [hcomp,←Measure.map_map E.measurable hg.measurable,hg.map_eq,hE.map_eq]
end
end Paper
#print axioms Paper.actualPortNativeSmoothCutoffInv432
#print axioms Paper.actualPortNativeSmoothCutoffConj432
#print axioms Paper.actualPortNativeShapeCutoffProd432
#print axioms Paper.actualPortTargetShapeWilsonWeight432
#print axioms Paper.actualPortTargetShapeGaugeNative432
#print axioms Paper.actualPortTargetShapeGaugeHaar432
