import ActualOldActualDQWeakPathReads432
import ActualOldFiniteDQPhysicalWeakAllColorRebound432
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
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualOldActualDQWeakPathAllColor432(hL:0<L)(r0:I)
    (member:ActualFirstVariableOffsetChoice L J→I)(K:ℕ)(ε:ℝ)(hε:0<ε):
    ∃δ:ℝ,0<δ∧∀(N:ℕ+)[NeZero N.val],∀(D:ActualFirstProtectedBondRecord432 N (I:=I) L J),
      D.r0=r0→D.member=member→∀(U:Config N.val)(g:Site N.val→SU2)(q:ActualOldDirectCol432 N)(α:ℝ),
      0≤α→(3*(K:ℝ))*α<δ→(3*(K:ℝ))^2*α<δ→‖D.zL‖<δ→‖D.zR‖<δ→L≤K→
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
      ∑c:Fin 3,(actualOldDirectProtectedColor432 N U D (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) c-
        actualFirstRecordRootedBondLinear432 D (fun e=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (e,c)))^2≤ε^2:=by
  obtain ⟨δ,hδ,hProp⟩:=actualOldFiniteDQPhysicalWeakAllColor432 hL r0 member (3*K) 1 ε (by norm_num) hε
  refine ⟨δ,hδ,?_⟩
  intro N inst D hr hm U g q α hα h1 h2 hzL hzR hLK hPair hRoot hPL hPR hRL hRR hLine hn
  exact hProp N D hr hm U (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) α hα
    (by simpa using h1) (by simpa using h2) hzL hzR
    (actualOldPhysicalRotatedSingleLieBound432 N g q)
    (actualOldPhysicalBasedClosedPathLen432 D.lift D.σL K hPair hRoot)
    (actualOldPhysicalBasedClosedPathLen432 D.lift D.σR K hPair hRoot)
    (fun d i=>(actualOldFiniteConnectorRouteLen432 D K hLK hRoot d i).trans (by omega))
    (actualOldPhysicalBasedClosedPathReads432 U D.rootL D.lift D.σL α hPL hRL)
    (actualOldPhysicalBasedClosedPathReads432 U D.rootR D.lift D.σR α hPR hRR)
    (actualOldFiniteConnectorRouteReads432 D U α hRL hRR hLine) hn
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldActualDQWeakPathAllColor432
