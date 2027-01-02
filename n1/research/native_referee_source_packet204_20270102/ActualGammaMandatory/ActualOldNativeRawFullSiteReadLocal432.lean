import ActualOldNativeRawFullReadRoster432
import ActualOldNativeRawReverseLikelihood432
/-! Complete physical stored-link read roster for the ORIGINAL moving
raw predictor and reverse likelihood, including all successful
pair/root tests, every axial fallback tag (not just chosen), every
eligible edge and four stored plaquette factors, and all sampled
bond connectors. Finset support can deduplicate physical link reads;
the original numerical ordered path products are unchanged. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedRootedPredictor851 ActualNativeGroupedPathPrice851 ActualFrameRowMinimizer851 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
noncomputable section
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

theorem actualOldNativeRawFullPairLocal432(U V:Config n)(y:Site m)
    (hl:∀l∈actualOldNativeRawFullSiteReads432 G y,U l=V l):
    rawPair432 G U y=rawPair432 G V y:=by
  funext i j o
  exact actualTransportReads U V _ _ (fun l h=>hl l (actualOldNativeRawFullPairMem432 G y i j o l h))
theorem actualOldNativeRawFullRootLocal432(U V:Config n)(y:Site m)
    (hl:∀l∈actualOldNativeRawFullSiteReads432 G y,U l=V l):
    rawRoot432 G U y=rawRoot432 G V y:=by
  funext i o
  exact actualTransportReads U V _ _ (fun l h=>hl l (actualOldNativeRawFullRootMem432 G y i o l h))
theorem actualOldNativeRawFullSiteTestLocal432(U V:Config n)(y:Site m)
    (hl:∀l∈actualOldNativeRawFullSiteReads432 G y,U l=V l):
    rawSiteOK432 G U y↔rawSiteOK432 G V y:=by
  unfold rawSiteOK432
  rw [actualOldNativeRawFullPairLocal432 G U V y hl,actualOldNativeRawFullRootLocal432 G U V y hl]
theorem actualOldNativeRawFullAxialLocal432(U V:Config n)(y:Site m)
    (hl:∀l∈actualOldNativeRawFullSiteReads432 G y,U l=V l)(a:TagA)(i:Patch):
    rawAxial432 G U y a i=rawAxial432 G V y a i:=by
  unfold rawAxial432
  have hroot:=actualTransportReads U V (G.axialRoot y a) (G.axialPath y a (G.root y))
    (fun l h=>hl l (actualOldNativeRawFullAxialMem432 G y a (G.root y) l h))
  have hmem:=actualTransportReads U V (G.axialRoot y a) (G.axialPath y a i)
    (fun l h=>hl l (actualOldNativeRawFullAxialMem432 G y a i l h))
  rw [hroot,hmem]
theorem actualOldNativeRawFullPlaquetteLocal432(U V:Config n)(y:Site m)
    (hl:∀l∈actualOldNativeRawFullSiteReads432 G y,U l=V l)(p:Face):
    plaquetteGroup U (G.face y p).1 (G.face y p).2.1 (G.face y p).2.2=
      plaquetteGroup V (G.face y p).1 (G.face y p).2.1 (G.face y p).2.2:=by
  let x:=(G.face y p).1
  let μ:=(G.face y p).2.1
  let ν:=(G.face y p).2.2
  have hh(l:Link n)(h:l∈actualOldNativeRawFaceStoredReads432 x μ ν):U l=V l:=
    hl l (actualOldNativeRawFullFaceMem432 G y p l h)
  change plaquetteGroup U x μ ν=plaquetteGroup V x μ ν
  unfold plaquetteGroup
  rw [hh (x,μ) (by simp [actualOldNativeRawFaceStoredReads432]),
      hh (advance x μ,ν) (by simp [actualOldNativeRawFaceStoredReads432]),
      hh (advance x ν,μ) (by simp [actualOldNativeRawFaceStoredReads432]),
      hh (x,ν) (by simp [actualOldNativeRawFaceStoredReads432])]
theorem actualOldNativeRawFullEligibilityLocal432(U V:Config n)(y:Site m)
    (hl:∀l∈actualOldNativeRawFullSiteReads432 G y,U l=V l)(a:TagA):
    rawSiteEligible432 G U y a↔rawSiteEligible432 G V y a:=by
  have hE:(∑e:Edge,chord (rawAxial432 G U y a (G.edgeStart y e)*
    U (G.site y (G.edgeStart y e),G.edgeAxis y e)*(rawAxial432 G U y a (G.edgeEnd y e))⁻¹))=
    (∑e:Edge,chord (rawAxial432 G V y a (G.edgeStart y e)*
    V (G.site y (G.edgeStart y e),G.edgeAxis y e)*(rawAxial432 G V y a (G.edgeEnd y e))⁻¹)):=by
    apply Finset.sum_congr rfl
    intro e _
    rw [actualOldNativeRawFullAxialLocal432 G U V y hl a (G.edgeStart y e),
        actualOldNativeRawFullAxialLocal432 G U V y hl a (G.edgeEnd y e),
        hl _ (actualOldNativeRawFullEdgeMem432 G y e)]
  have hP:(∑p:Face,chord (plaquetteGroup U (G.face y p).1 (G.face y p).2.1 (G.face y p).2.2))=
    (∑p:Face,chord (plaquetteGroup V (G.face y p).1 (G.face y p).2.1 (G.face y p).2.2)):=by
    apply Finset.sum_congr rfl
    intro p _
    rw [actualOldNativeRawFullPlaquetteLocal432 G U V y hl p]
  unfold rawSiteEligible432
  rw [hE,hP]
theorem actualOldNativeRawFullRootedMinLocal432(U V:Config n)(y:Site m)
    (hl:∀l∈actualOldNativeRawFullSiteReads432 G y,U l=V l):
    rawRootedMin432 G U y=rawRootedMin432 G V y:=by
  have hp:=actualOldNativeRawFullPairLocal432 G U V y hl
  exact congrArg (fun P:Patch→Patch→Order→SU2=>
    Classical.choose (actualRootedMinimumExists P (actualOldUniformReference432 Order) (G.root y))) hp
theorem actualOldNativeRawFullSelectedFrameLocal432(U V:Config n)(a:Site m→TagA)(y:Site m)
    (hl:∀l∈actualOldNativeRawFullSiteReads432 G y,U l=V l)(i:Patch):
    rawSelectedFrame432 G U a y i=rawSelectedFrame432 G V a y i:=by
  classical
  have ht:=actualOldNativeRawFullSiteTestLocal432 G U V y hl
  unfold rawSelectedFrame432
  by_cases h:rawSiteOK432 G U y
  · simp only [if_pos h,if_pos (ht.mp h),actualOldNativeRawFullRootedMinLocal432 G U V y hl]
  · simp only [if_neg h,if_neg (fun hV=>h (ht.mpr hV)),actualOldNativeRawFullAxialLocal432 G U V y hl]
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullSiteTestLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullEligibilityLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullSelectedFrameLocal432
