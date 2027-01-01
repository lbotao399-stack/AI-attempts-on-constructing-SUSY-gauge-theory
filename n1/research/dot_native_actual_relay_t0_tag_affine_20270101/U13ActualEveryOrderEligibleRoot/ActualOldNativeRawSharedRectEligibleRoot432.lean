import ActualOldNativeRawSharedInternalFaceEquiv432
import ActualOldNativeCoarseBoxOrderedFacePositive432
import ActualOldNativeRawSharedPairTotalL1432
/-! Actual complete original fitted patch admits a genuine axial
eligible tag, using the existing original rectangle average bound.
Root normalization contributes only a common SU2 conjugation; actual
positive internal edges and sorted faces are enumerated exactly once.
No weak-field assumption, independent frame or arbitrary hElig. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (p:ℕ)(eP:I≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)
local notation "R" y => fineCenter step.L step.hL hNM y
local notation "AE" => actualOldRawSharedInternalEdgeEquiv432 T p eP hLift
local notation "AF" => actualOldRawSharedInternalFaceEquiv432 T p eP hLift

include hLift
theorem actualOldNativeRawSharedAxialRectRead432(U:Config N.val)(y:Site M.val)(a:TagA)(i:I):
    rawAxial432 G U y a i=
      (actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (eP T.r0))⁻¹*
        actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (eP i):=by
  unfold rawAxial432 actualOldAxialFrame432 actualOldFramePatchSite432 actualOldFramePatchPath432
  simp only [actualOldNativeRawSharedSiteGeometry432,hLift]

theorem actualOldNativeRawSharedSiteRectRead432(y:Site M.val)(i:I):
    (G).site y i=actualOldFramePatchSite432 (R y) p (eP i):=by
  unfold actualOldFramePatchSite432
  rw [hLift]
  rfl

theorem actualOldNativeRawSharedRectEdgeEnd432(e:ActualOldRawPatchEdge432 T.lift):
    eP e.val.2.1=actualOldRectInternalEdgeEnd432 p (AE e):=by
  apply actualOldFramePatchOffsetInjective432 p
  rw [hLift,actualOldRectInternalEdgeEndLift432]
  change T.lift e.val.2.1=actualOldFramePatchOffset432 p (eP e.val.1)+actualOldRawPatchUnit432 e.val.2.2
  rw [hLift]
  exact e.property

theorem actualOldNativeRawSharedAxialEdgePrice432(U:Config N.val)(y:Site M.val)(a:TagA)
    (e:ActualOldRawPatchEdge432 T.lift):
    chord (rawAxial432 G U y a ((G).edgeStart y e)*U ((G).site y ((G).edgeStart y e),(G).edgeAxis y e)*
      (rawAxial432 G U y a ((G).edgeEnd y e))⁻¹)=
    chord (actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (AE e).val.1*
      U (actualOldFramePatchSite432 (R y) p (AE e).val.1,(AE e).val.2)*
      (actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (actualOldRectInternalEdgeEnd432 p (AE e)))⁻¹):=by
  rw [actualOldNativeRawSharedAxialRectRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift,
    actualOldNativeRawSharedAxialRectRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift,
    actualOldNativeRawSharedSiteRectRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift]
  let z:=(actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (eP T.r0))⁻¹
  let u:=actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (eP e.val.1)
  let v:=actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (eP e.val.2.1)
  let w:=U (actualOldFramePatchSite432 (R y) p (eP e.val.1),e.val.2.2)
  have he:=actualOldNativeRawSharedRectEdgeEnd432 T p eP hLift e
  have hv:v=actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (actualOldRectInternalEdgeEnd432 p (AE e)):=by
    unfold v
    rw [he]
  change chord ((z*u)*w*(z*v)⁻¹)=chord (u*w*(actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1)
    (actualOldRectInternalEdgeEnd432 p (AE e)))⁻¹)
  rw [←hv,show z*u*w*(z*v)⁻¹=z*(u*w*v⁻¹)*z⁻¹ by group,chordConj]

theorem actualOldNativeRawSharedAxialEdgeSum432(U:Config N.val)(y:Site M.val)(a:TagA):
    (∑e:ActualOldRawPatchEdge432 T.lift,
      chord (rawAxial432 G U y a ((G).edgeStart y e)*U ((G).site y ((G).edgeStart y e),(G).edgeAxis y e)*
        (rawAxial432 G U y a ((G).edgeEnd y e))⁻¹))=
    ∑q:ActualOldRectInternalEdgeIndex432 p,
      chord (actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) q.val.1*
        U (actualOldFramePatchSite432 (R y) p q.val.1,q.val.2)*
        (actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (actualOldRectInternalEdgeEnd432 p q))⁻¹):=by
  calc
    _=∑e:ActualOldRawPatchEdge432 T.lift,
      chord (actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (AE e).val.1*
        U (actualOldFramePatchSite432 (R y) p (AE e).val.1,(AE e).val.2)*
        (actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (actualOldRectInternalEdgeEnd432 p (AE e)))⁻¹):=
      Finset.sum_congr rfl (fun e _=>actualOldNativeRawSharedAxialEdgePrice432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift U y a e)
    _=_:=Equiv.sum_comp AE (fun q:ActualOldRectInternalEdgeIndex432 p=>
      chord (actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) q.val.1*
        U (actualOldFramePatchSite432 (R y) p q.val.1,q.val.2)*
        (actualOldAxialFrame432 U (R y) p (axialDecode y a).2 (eP (axialDecode y a).1) (actualOldRectInternalEdgeEnd432 p q))⁻¹))

theorem actualOldNativeRawSharedFaceSum432(U:Config N.val)(y:Site M.val):
    (∑f:ActualOldRawPatchFace432 T.lift,
      chord (plaquetteGroup U ((G).face y f).1 ((G).face y f).2.1 ((G).face y f).2.2))=
      ∑q:ActualOldRectInternalSortedFace432 p,
        chord (plaquetteGroup U (actualOldFramePatchSite432 (R y) p q.val.1) q.val.2.1 q.val.2.2):=by
  calc
    _=∑f:ActualOldRawPatchFace432 T.lift,
      chord (plaquetteGroup U (actualOldFramePatchSite432 (R y) p (AF f).val.1) (AF f).val.2.1 (AF f).val.2.2):=by
      apply Finset.sum_congr rfl
      intro f _
      change chord (plaquetteGroup U ((G).site y f.val.1) f.val.2.1 f.val.2.2)=
        chord (plaquetteGroup U (actualOldFramePatchSite432 (R y) p (eP f.val.1)) f.val.2.1 f.val.2.2)
      rw [actualOldNativeRawSharedSiteRectRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift]
    _=_:=Equiv.sum_comp AF (fun q:ActualOldRectInternalSortedFace432 p=>
      chord (plaquetteGroup U (actualOldFramePatchSite432 (R y) p q.val.1) q.val.2.1 q.val.2.2))

theorem actualOldNativeRawSharedEligibleRootForOrder432(U:Config N.val)(y:Site M.val)(hp:0<p)
    (hCn:4*(p:ℝ)≤Cn)(hDecode:Function.Surjective (axialDecode y))(o:FrameOrder):
    ∃a:TagA,rawSiteEligible432 G U y a ∧ (axialDecode y a).2=o:=by
  classical
  obtain ⟨r,hr⟩:=actualOldAxialGoodRoot432 U (R y) p hp o
  obtain ⟨a,ha⟩:=hDecode (eP.symm r,o)
  refine ⟨a,?_,congrArg Prod.snd ha⟩
  unfold rawSiteEligible432
  rw [actualOldNativeRawSharedAxialEdgeSum432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift,
    actualOldNativeRawSharedFaceSum432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift,ha]
  simp only [Equiv.apply_symm_apply]
  rw [actualOldRectOrderedFaceSumPositive432] at hr
  have hf:0≤∑q:ActualOldRectInternalSortedFace432 p,
    chord (plaquetteGroup U (actualOldFramePatchSite432 (R y) p q.val.1) q.val.2.1 q.val.2.2):=
    Finset.sum_nonneg (fun _ _=>by unfold chord;exact Real.sqrt_nonneg _)
  refine hr.trans ?_
  change 2*(p:ℝ)*(2*_)≤Cn*_
  nlinarith [mul_le_mul_of_nonneg_right hCn hf]

theorem actualOldNativeRawSharedEligibleRootExists432(U:Config N.val)(y:Site M.val)(hp:0<p)
    (hCn:4*(p:ℝ)≤Cn)(hDecode:Function.Surjective (axialDecode y)):
    ∃a:TagA,rawSiteEligible432 G U y a:=by
  obtain ⟨a,ha,ho⟩:=actualOldNativeRawSharedEligibleRootForOrder432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    p eP hLift U y hp hCn hDecode (Equiv.refl _)
  exact ⟨a,ha⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSharedAxialRectRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSharedAxialEdgeSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSharedFaceSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSharedEligibleRootForOrder432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSharedEligibleRootExists432
