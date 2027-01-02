import ActualOldActualDQWeakPathReads432
import ActualOldNativeAnnularFiniteDQPhysicalLinear432
import ActualOldPhysicalRotatedSingleLieBound432
/-! Actual physical three-color weak DQ bound on original pair/root and
middle path bank, for one original gauge-rotated direct column. Radius
before physical period; selected endpoint log and mean admission are
the original actual physical record requirements. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualOldNativeAnnularDQPhysicalRotatedColumnLinear432(hL:0<L)(r0:I)
    (member:ActualFirstVariableOffsetChoice L J→I)(K:ℕ)(Zcap:ℝ)(hZ:0≤Zcap)(c:Fin 3):
    ∃r C:ℝ,0<r∧0≤C∧∀(N:ℕ+)[NeZero N.val],∀(D:ActualFirstProtectedBondRecord432 N (I:=I) L J),
      D.r0=r0→D.member=member→∀(U:Config N.val)(g:Site N.val→SU2)(q:ActualOldDirectCol432 N)(α:ℝ),
      0≤α→α≤r→‖D.zL‖≤Zcap*α→‖D.zR‖≤Zcap*α→L≤K→
      (∀i j o,(actualOrderedLiftRoute o (D.lift j-D.lift i)).length≤K)→
      (∀i o,(actualOrderedLiftRoute o (D.lift i)).length≤K)→
      (∀i j o,∀f∈actualRouteReads (endSigned D.rootL (canonicalRoute (D.lift i)))
        (actualOrderedLiftRoute o (D.lift j-D.lift i)),chord (U f)≤α)→
      (∀i j o,∀f∈actualRouteReads (endSigned D.rootR (canonicalRoute (D.lift i)))
        (actualOrderedLiftRoute o (D.lift j-D.lift i)),chord (U f)≤α)→
      (∀i o,∀f∈actualRouteReads D.rootL (actualOrderedLiftRoute o (D.lift i)),chord (U f)≤α)→
      (∀i o,∀f∈actualRouteReads D.rootR (actualOrderedLiftRoute o (D.lift i)),chord (U f)≤α)→
      (∀d,∀f∈actualRouteReads (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl D.axis)),chord (U f)≤α)→
      (actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
        0 D.zL D.zR D.r0 L J D.axis D.member≠0)→
      |actualOldDirectProtectedColor432 N U D (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) c-
        actualFirstRecordRootedBondLinear432 D (fun e=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (e,c))|≤C*α:=by
  obtain ⟨r,C,hr,hC,hProp⟩:=actualOldNativeAnnularFiniteDQPhysicalLinear432 hL r0 member (3*K) 1 Zcap (by norm_num) hZ c
  refine ⟨r,C,hr,hC,?_⟩
  intro N inst D hr0 hm U g q α hα h1 hzL hzR hLK hPair hRoot hPL hPR hRL hRR hLine hn
  exact hProp N D hr0 hm U (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) α hα
    h1 hzL hzR
    (actualOldPhysicalRotatedSingleLieBound432 N g q)
    (actualOldPhysicalBasedClosedPathLen432 D.lift D.σL K hPair hRoot)
    (actualOldPhysicalBasedClosedPathLen432 D.lift D.σR K hPair hRoot)
    (fun d i=>(actualOldFiniteConnectorRouteLen432 D K hLK hRoot d i).trans (by omega))
    (actualOldPhysicalBasedClosedPathReads432 U D.rootL D.lift D.σL α hPL hRL)
    (actualOldPhysicalBasedClosedPathReads432 U D.rootR D.lift D.σR α hPR hRR)
    (actualOldFiniteConnectorRouteReads432 D U α hRL hRR hLine) hn
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAnnularDQPhysicalRotatedColumnLinear432
