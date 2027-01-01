import ActualOldNativeSameBorelSelectedDQWeakRebound432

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
open Classical
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 6000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
theorem actualOldNativeSameBorelSelectedDQWeakUniformRoster432(K:ℕ)(ε:ℝ)(hε:0<ε):
    ∃δ:ℝ,0<δ∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],∀(hNM:N.val=step.L*M.val),
      ∀(T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I)),
      ∀(TagA TagB:Type)[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB],
      ∀(axialDecode:Site M.val→TagA→I×FrameOrder)
      (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
      (δF δQ Cn:ℝ)(U:Config N.val)(q:ActualOldDirectCol432 N)(g:Site N.val→SU2)
      (a:Site M.val→TagA)(β:Link M.val→TagB)(e:Link M.val)(α:ℝ),
      0≤δF→δF≤actualOldNativeRawBorelUniformThreshold432→δQ≤1→0≤α→
      3*(K:ℝ)*α<δ→(3*(K:ℝ))^2*α<δ→3*(K:ℝ)*α≤actualOldNativeUniformDeltaF432→
      3*actualOldNativeUniformLogBound432 (3*(K:ℝ)*α)<δ→step.L≤K→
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
      ∑c:Fin 3,(actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
        (actualOldProtectedRecordGauge432 N g D) (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) c-
        actualFirstRecordRootedBondLinear432 D (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,c)))^2≤ε^2 :=by
  classical
  let S:=I×(ActualFirstVariableOffsetChoice step.L step.J→I)
  let r:S→ℝ:=fun s=>Classical.choose (actualOldNativeSameBorelSelectedDQWeak432 (step:=step) s.1 s.2 K ε hε)
  have hpos:∀s:S,0<r s:=fun s=>(Classical.choose_spec (actualOldNativeSameBorelSelectedDQWeak432 (step:=step) s.1 s.2 K ε hε)).1
  let δ:=Finset.univ.inf' (Finset.univ_nonempty (α:=S)) r
  have hδ:0<δ:=by
    dsimp [δ]
    exact (Finset.lt_inf'_iff _).2 (fun s _=>hpos s)
  refine ⟨δ,hδ,?_⟩
  intro N M ninst minst hNM T TagA TagB ia na ib nb axialDecode member decode δF δQ Cn U q g a β e α hF hFsmall hQ hα h1 h2 hsmall hlog hLK hmask hmem hPair hRoot hP hR hLine
  let s:S:=(T.r0,T.member)
  have hle:δ≤r s:=Finset.inf'_le r (Finset.mem_univ s)
  have hprop:=(Classical.choose_spec (actualOldNativeSameBorelSelectedDQWeak432 (step:=step) s.1 s.2 K ε hε)).2
  exact hprop N M hNM T rfl rfl TagA TagB axialDecode member decode δF δQ Cn U q g a β e α
    hF hFsmall hQ hα (h1.trans_le hle) (h2.trans_le hle) hsmall (hlog.trans_le hle)
    hLK hmask hmem hPair hRoot hP hR hLine
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelSelectedDQWeakUniformRoster432
