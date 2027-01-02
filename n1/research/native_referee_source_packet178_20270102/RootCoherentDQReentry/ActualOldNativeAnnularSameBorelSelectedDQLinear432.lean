import ActualOldNativeAnnularDQPhysicalRotatedColumnLinear432
import ActualOldSameBorelWeakLogCap432
import ActualOldPhysicalBasedChordBound432
import ActualOldSameBorelSelectedDQTransformedMeanNonzero432

/-! Original chosen Borel frame bank: physical three-color weak radius is
chosen before the period, from fixed lifted roster/member data alone.
Endpoint logs are paid by actual read-field chord bounds and the actual
normalized connector denominator by successful historical masks. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 6000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
theorem actualOldNativeAnnularSameBorelSelectedDQLinear432(r0:I)
    (mem:ActualFirstVariableOffsetChoice step.L step.J→I)(K:ℕ)(c:Fin 3):
    ∃r C:ℝ,0<r∧0≤C∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],∀(hNM:N.val=step.L*M.val),
      ∀(T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I)), T.r0=r0→T.member=mem→
      ∀(TagA TagB:Type)[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB],
      ∀(axialDecode:Site M.val→TagA→I×FrameOrder)
      (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
      (δF δQ Cn:ℝ)(U:Config N.val)(q:ActualOldDirectCol432 N)(g:Site N.val→SU2)
      (a:Site M.val→TagA)(β:Link M.val→TagB)(e:Link M.val)(α:ℝ),
      0≤δF→δF≤actualOldNativeRawBorelUniformThreshold432→δQ≤1→0≤α→
      α≤r→3*(K:ℝ)*α≤actualOldNativeUniformDeltaF432→step.L≤K→
      (let G:=actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
       rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e)→
      (∀d,member e (decode e d)=T.member d)→
      (∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)→
      (∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)→
      (∀y, (y=e.1∨y=advance e.1 e.2)→∀i j o,∀f∈actualRouteReads
        (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift i)))
        (actualOrderedLiftRoute o (T.lift j-T.lift i)),chord (actualOldLocalGaugeField432 g U f)≤α)→
      (∀y, (y=e.1∨y=advance e.1 e.2)→∀i o,∀f∈actualRouteReads
        (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute o (T.lift i)),
         chord (actualOldLocalGaugeField432 g U f)≤α)→
      (∀d,∀f∈actualRouteReads (endSigned (fineCenter step.L step.hL hNM e.1)
          (canonicalRoute (actualFirstVariableOffset step.L step.J d)))
        (List.replicate step.L (.inl e.2)),chord (actualOldLocalGaugeField432 g U f)≤α)→
      let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J
        (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U) step.hL hNM e
      |actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
        (actualOldProtectedRecordGauge432 N g D) (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) c-
        actualFirstRecordRootedBondLinear432 D (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,c))|≤C*α:=by
  let Zcap:=3*actualOldNativeUniformLogBound432 (3*(K:ℝ))
  obtain ⟨r,C,hr,hC,hprop⟩:=actualOldNativeAnnularDQPhysicalRotatedColumnLinear432 step.hL r0 mem K Zcap (by unfold Zcap actualOldNativeUniformLogBound432;positivity) c
  refine ⟨r,C,hr,hC,?_⟩
  intro N M ninst minst hNM T hr0 hm TagA TagB ia na ib nb axialDecode member decode δF δQ Cn U q g a β e α hF hFsmall hQ hα h1 hsmall hLK hmask hmem hPair hRoot hP hR hLine
  let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J
        (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U) step.hL hNM e
  let R:=actualOldProtectedRecordGauge432 N g D
  have hBased:∀y,(y=e.1∨y=advance e.1 e.2)→∀i j o,
      chord (actualOldOrderedCompactBasedPair432 (actualOldLocalGaugeField432 g U)
        (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o)≤3*(K:ℝ)*α:=by
    intro y hy
    exact actualOldPhysicalBasedChordBound432 _ _ _ _ K α hα hPair hRoot (hP y hy) (hR y hy)
  have hlog:3*actualOldNativeUniformLogBound432 (3*(K:ℝ)*α)=Zcap*α:=by
    unfold Zcap actualOldNativeUniformLogBound432
    ring
  have hzL:‖R.zL‖≤Zcap*α:=by
    rw [←hlog]
    exact actualOldSameBorelWeakLogCap432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      g U e.1 (3*(K:ℝ)*α) (by positivity) hsmall (hBased e.1 (Or.inl rfl))
  have hzR:‖R.zR‖≤Zcap*α:=by
    rw [←hlog]
    exact actualOldSameBorelWeakLogCap432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      g U (advance e.1 e.2) (3*(K:ℝ)*α) (by positivity) hsmall (hBased _ (Or.inr rfl))
  have hn:=actualOldSameBorelSelectedDQTransformedMeanNonzero432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U q g a β hQ e hF hFsmall hmask.1 hmask.2.1 hmask.2.2 hmem
  exact hprop N R hr0 hm (actualOldJetGaugeField432 g U) g q α hα h1 hzL hzR hLK hPair hRoot
    (hP e.1 (Or.inl rfl)) (hP (advance e.1 e.2) (Or.inr rfl)) (hR e.1 (Or.inl rfl)) (hR (advance e.1 e.2) (Or.inr rfl)) hLine hn
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSameBorelSelectedDQLinear432
