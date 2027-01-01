import ActualOldNativeRawSharedInternalEdgeEquiv432
import ActualOldNativeRawProtectedFrameL1432
import ActualOldNativeRawSelectedTwoFrameL1432

/-! Actual original (10.4) mean/sample branch: the prescribed
common frame weighted connector L1 gives a bound for the same raw
chosen predictor. Both min and sampled branches, no small-field
assumption and no reselecting an independent minimizer. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualNativeQuaternionChord851 XuGap.ActualPredictorTrueMean851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualFrameRowMinimizer851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedPathStokes948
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

def actualOldNativeRawSharedInternalChord432(U:Config N.val)(y:Site M.val):ℝ:=
  ∑x:ActualStationaryRectPoint432 p,∑i:Fin 4,
    actualOldRectInternalPrice432 p (fun x i=>chord (U
      (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p x,i))) x i

include hLift
theorem actualOldNativeRawSharedPairRectRead432(U:Config N.val)(y:Site M.val)(i j:I)(o:FrameOrder):
    rawPair432 G U y i j o=signedTransport U
      (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p (eP i))
      (actualOldFramePatchPath432 p o (eP i) (eP j)):=by
  unfold rawPair432 actualOldFramePatchSite432 actualOldFramePatchPath432
  simp only [actualOldNativeRawSharedSiteGeometry432,hLift]

theorem actualOldNativeRawSharedPairTotalL1432(U:Config N.val)(y:Site M.val):
    actualOldPairChordTotal432 (rawPair432 G U y) (actualOldUniformReference432 FrameOrder)≤
      (p:ℝ)^5*(actualOldNativeRawSharedInternalChord432 (step:=step) (hNM:=hNM) p U y):=by
  classical
  let w:=actualOldUniformReference432 FrameOrder
  have hfixed(o:FrameOrder):
      (∑i:I,∑j:I,chord (rawPair432 G U y i j o))≤
      (p:ℝ)^5*(actualOldNativeRawSharedInternalChord432 (step:=step) (hNM:=hNM) p U y):=by
    simp_rw [actualOldNativeRawSharedPairRectRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift]
    have he:(∑i:I,∑j:I,chord (signedTransport U
      (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p (eP i))
      (actualOldFramePatchPath432 p o (eP i) (eP j))))=
      ∑x:ActualStationaryRectPoint432 p,∑z:ActualStationaryRectPoint432 p,chord (signedTransport U
      (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p x)
      (actualOldFramePatchPath432 p o x z)):=by
      calc
        _=∑i:I,∑z:ActualStationaryRectPoint432 p,chord (signedTransport U
          (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p (eP i))
          (actualOldFramePatchPath432 p o (eP i) z)):=Finset.sum_congr rfl (fun i _=>eP.sum_comp _)
        _=_:=eP.sum_comp (fun x=>∑z:ActualStationaryRectPoint432 p,chord (signedTransport U
          (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p x)
          (actualOldFramePatchPath432 p o x z)))
    rw [he]
    exact actualOldNativeRectPairChordTotal432 U (fineCenter step.L step.hL hNM y) p o
  unfold actualOldPairChordTotal432
  change (∑i:I,∑j:I,∑o:FrameOrder,w o*chord (rawPair432 G U y i j o))≤_
  have he:(∑i:I,∑j:I,∑o:FrameOrder,w o*chord (rawPair432 G U y i j o))=
      ∑o:FrameOrder,w o*(∑i:I,∑j:I,chord (rawPair432 G U y i j o)):=by
    calc
      _=∑i:I,∑o:FrameOrder,∑j:I,w o*chord (rawPair432 G U y i j o):=
        Finset.sum_congr rfl (fun i _=>Finset.sum_comm)
      _=∑o:FrameOrder,∑i:I,∑j:I,w o*chord (rawPair432 G U y i j o):=Finset.sum_comm
      _=_:=by simp_rw [Finset.mul_sum]
  rw [he]
  calc
    _≤∑o:FrameOrder,w o*((p:ℝ)^5*(actualOldNativeRawSharedInternalChord432 (step:=step) (hNM:=hNM) p U y)):=
      Finset.sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left (hfixed o) (actualOldUniformReferenceNonneg432 _ _))
    _=_:=by rw [←Finset.sum_mul,actualOldUniformReferenceUnit432,one_mul]

theorem actualOldNativeRawSharedInternalChordEq432(U:Config N.val)(y:Site M.val):
    (actualOldNativeRawSharedInternalChord432 (step:=step) (hNM:=hNM) p U y)=
      ∑e:ActualOldRawPatchEdge432 T.lift,chord (U ((G).site y ((G).edgeStart y e),(G).edgeAxis y e)):=by
  classical
  let e:=actualOldRawSharedInternalEdgeEquiv432 T p eP hLift
  unfold actualOldNativeRawSharedInternalChord432
  let f:=fun q:ActualStationaryRectPoint432 p×Fin 4=>actualOldRectInternalPrice432 p
      (fun x i=>chord (U (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p x,i))) q.1 q.2
  have hpSum:(∑x:ActualStationaryRectPoint432 p,∑i:Fin 4,f (x,i))=∑q,f q:=(Fintype.sum_prod_type f).symm
  change (∑x:ActualStationaryRectPoint432 p,∑i:Fin 4,f (x,i))=_
  rw [hpSum]
  have hsum:(∑q:ActualStationaryRectPoint432 p×Fin 4,actualOldRectInternalPrice432 p
      (fun x i=>chord (U (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p x,i))) q.1 q.2)=
    ∑q:ActualOldRectInternalEdgeIndex432 p,chord (U (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p q.val.1,q.val.2)):=by
      unfold actualOldRectInternalPrice432
      let Q:=ActualStationaryRectPoint432 p×Fin 4
      let P:=fun q:Q=>actualOldRectInternalEdge432 p q.1 q.2
      let F:=fun q:Q=>chord (U (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p q.1,q.2))
      change (∑q:Q,if P q then F q else 0)=∑q:ActualOldRectInternalEdgeIndex432 p,F q.val
      rw [←Finset.sum_filter]
      have hEq: (Finset.univ:Finset (ActualOldRectInternalEdgeIndex432 p))=(Finset.univ:Finset Q).subtype P:=by
        ext q;constructor
        · intro _;exact Finset.mem_subtype.mpr (Finset.mem_univ _)
        · intro _;exact Finset.mem_univ _
      rw [hEq]
      exact (Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ:Finset Q)) F (p:=P)).symm
  change (∑q:ActualStationaryRectPoint432 p×Fin 4,actualOldRectInternalPrice432 p
      (fun x i=>chord (U (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p x,i))) q.1 q.2)=_
  rw [hsum,←e.sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  change chord (U (actualOldFramePatchSite432 (fineCenter step.L step.hL hNM y) p (eP q.val.1),q.val.2.2))=_
  unfold actualOldFramePatchSite432
  rw [hLift]
  rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSharedPairTotalL1432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSharedInternalChordEq432
