import ActualOldNativeAnnularRootedSineInsertionPrice432
import ActualOldNativeAnnularNoiseSineTaylorFold432
import ActualOldNativeAnnularGaugeFlatDirection432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}[NeZero N.val]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
-- Fixed original record, one unchanged coarse residual, and the same
-- physical gauge-rotated directional column. Only true local reads
-- contribute to the supported derivative discrepancy.
theorem actualOldNativeAnnularRootedNoiseSineFold432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (U:Config N.val)(E:Finset (Link N.val))(g:Site N.val→SU2)
    (w:ActualFrameInput N.val)(c:Fin 3)
    (F0 F1 A0 A1 δ W Ad:ℝ)(d:ActualOldDirectCol432 N→ℝ)
    (hA0:0≤A0)(hA1:0≤A1)(hδ:0≤δ)(hW:0≤W)(hW1:W≤1)(hAd:0≤Ad)
    (hU:∀f∈E,chord (U f)≤δ)
    (hw:∀f,‖fun k:Fin 3=>actualOldFrameInputGauge432 g w (f,k)‖≤W)
    (hz:∀f,f∉E→actualOldFrameInputGauge432 g w (f,c)=0)
    (K:ℕ)(hLK:L≤K)
    (hPL:∀x y o,((actualOrderedFrameTable D.rootL D.lift D.σL).pair x y o).length≤K)
    (hPR:∀x y o,((actualOrderedFrameTable D.rootR D.lift D.σR).pair x y o).length≤K)
    (C:ℝ)
    (h0:|F0-(C-actualFirstRecordRootedBondLinear432 D
      (fun f=>actualOldSineZeroNative432 U E f c))|≤A0)
    (h1:|F1-(C-actualFirstRecordRootedBondLinear432 D (fun f=>
      actualOldSineZeroNative432
        (actualOldPhysicalInsertedField432 U (actualOldFrameInputGauge432 g w)) E f c))|≤A1)
    (P:Finset (ActualOldDirectCol432 N))(B:ℝ)(hB:0≤B)
    (hSupp:∀q,q∉P→d q=actualFirstRecordRootedBondLinear432 D
      (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,c)))
    (hD:∀q∈P,|d q-actualFirstRecordRootedBondLinear432 D
      (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,c))|≤Ad)
    (hwb:∀q∈P,|w q|≤B):
    |F1-F0+∑q,w q*d q|≤A0+A1+5*(K:ℝ)*(W^2+2*W*δ)+(P.card:ℝ)*B*Ad:=by
  let C0:=C-actualFirstRecordRootedBondLinear432 D (fun f=>actualOldSineZeroNative432 U E f c)
  let C1:=C-actualFirstRecordRootedBondLinear432 D (fun f=>actualOldSineZeroNative432
    (actualOldPhysicalInsertedField432 U (actualOldFrameInputGauge432 g w)) E f c)
  let Lw:=actualFirstRecordRootedBondLinear432 D (fun f=>actualOldFrameInputGauge432 g w (f,c))
  let dFlat:=fun q:ActualOldDirectCol432 N=>actualFirstRecordRootedBondLinear432 D
    (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,c))
  have hS0:=actualOldNativeAnnularRootedSineInsertionPrice432 hL D U E
    (actualOldFrameInputGauge432 g w) c δ W hδ hW hW1 hU hw hz K hLK hPL hPR
  have hS:|C1-C0+Lw|≤5*(K:ℝ)*(W^2+2*W*δ):=by
    have he:C1-C0+Lw=-(actualFirstRecordRootedBondLinear432 D
        (fun f=>actualOldSineZeroNative432
          (actualOldPhysicalInsertedField432 U (actualOldFrameInputGauge432 g w)) E f c)-
      actualFirstRecordRootedBondLinear432 D (fun f=>actualOldSineZeroNative432 U E f c)-Lw):=by
      unfold C1 C0;ring
    rw [he,abs_neg]
    exact hS0
  have hLw:Lw=∑q,w q*dFlat q:=actualOldNativeAnnularFlatDirectionSum432 D g c w
  exact actualOldNativeAnnularNoiseSineTaylorFold432 P w d dFlat F0 F1 C0 C1 Lw
    A0 A1 (5*(K:ℝ)*(W^2+2*W*δ)) Ad B hA0 hA1 (by positivity) hAd hB
    h0 h1 hS hLw hSupp hD hwb
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRootedNoiseSineFold432
