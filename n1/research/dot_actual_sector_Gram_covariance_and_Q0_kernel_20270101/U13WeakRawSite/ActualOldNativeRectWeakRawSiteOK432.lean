import ActualOldNativeRawSharedPairTotalL1432
import ActualOldNativeCommonCoarseBoxLinkPrice432
import ActualOldNativeRawPatchFaceBoxGeometry432
import ActualOldNativeRawGaugeGeometry432

/-! Weak literal raw site test from actual local rectangle face cap, without
assuming globally weak selected field or any particular minimum. All 24
orders are protected by the same common axial gauge comparison. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualRepairPathCompatibility851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualReplicaPlaquette851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))
local notation "Lift" => T.lift
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

theorem actualOldNativeRectWeakOrderedFaceSum432(U:Config N.val)(root:Site N.val)(p:ℕ)(a:ℝ)(ha:0≤a)
    (hFace:∀f:ActualOldRectInternalSortedFace432 p,
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p f.val.1)
        f.val.2.1 f.val.2.2)≤a):
    actualOldRectOrderedFaceSum432 U root p≤16*(p:ℝ)^4*a:=by
  classical
  unfold actualOldRectOrderedFaceSum432
  have hval:∀i j f,actualOldRectInternalFacePrice432 U root p f i j≤a:=by
    intro i j f
    unfold actualOldRectInternalFacePrice432
    split
    · rename_i h
      rcases lt_or_gt_of_ne h.1 with hi|hj
      · exact hFace ⟨(f,i,j),hi,h.2.1,h.2.2⟩
      · rw [actualOldNativePlaquetteGroupSwap432,chordInv]
        exact hFace ⟨(f,j,i),hj,h.2.2,h.2.1⟩
    · exact ha
  calc
    _≤∑i:Fin 4,∑j:Fin 4,∑f:ActualStationaryRectPoint432 p,a:=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>Finset.sum_le_sum
        (fun f _=>hval i j f)))
    _= _:=by simp [ActualStationaryRectPoint432,Finset.sum_const,nsmul_eq_mul,Fintype.card_fun];ring

theorem actualOldNativeRectPairEach432(U:Config N.val)(root:Site N.val)(p:ℕ)
    (hpn:p≤N.val)(o:FrameOrder)(a b:ActualStationaryRectPoint432 p):
    chord (signedTransport U (actualOldFramePatchSite432 root p a)
      (actualOldFramePatchPath432 p o a b))≤
      (p:ℝ)^5*∑e∈actualOldRectInternalLinkSet432 root p,chord (U e):=by
  classical
  let f:=fun a' b':ActualStationaryRectPoint432 p=>chord (signedTransport U
    (actualOldFramePatchSite432 root p a') (actualOldFramePatchPath432 p o a' b'))
  have hf:∀a' b',0≤f a' b':=by intro a' b'; exact Real.sqrt_nonneg _
  have hs1:f a b≤∑b',f a b':=Finset.single_le_sum (fun b' _=>hf a b') (Finset.mem_univ b)
  have hs2:(∑b',f a b')≤∑a',∑b',f a' b':=
    Finset.single_le_sum (fun a' _=>Finset.sum_nonneg (fun b' _=>hf a' b')) (Finset.mem_univ a)
  have htotal:=actualOldNativeRectPairChordTotal432 U root p o
  have he:=actualOldRectInternalChordSet432 U root p hpn
  rw [he] at htotal
  exact hs1.trans (hs2.trans htotal)

variable (p:ℕ)(eP:It≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)

include hLift
theorem actualOldNativeRawSharedWeakSiteOK432(hp:0<p)(hpn:p≤N.val)(U:Config N.val)
    (y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(a:ℝ)(ha:0≤a)(hsmall:96*(p:ℝ)^10*a<δF)
    (hFace:∀f:ActualOldRectInternalSortedFace432 p,
      chord (plaquetteGroup U (actualOldFramePatchSite432
        (fineCenter step.L step.hL hNM y) p f.val.1) f.val.2.1 f.val.2.2)≤a):
    rawSiteOK432 G U y:=by
  classical
  let root:=fineCenter step.L step.hL hNM y
  obtain ⟨g,hg⟩:=actualOldRectCommonAxialGaugeBound432 U root p hp hpn (Equiv.refl _)
  have hb:=actualOldNativeRectWeakOrderedFaceSum432 U root p a ha hFace
  have hlink:(∑e∈actualOldRectInternalLinkSet432 root p,chord (actualOldLocalGaugeField432 g U e))≤32*(p:ℝ)^5*a:=by
    refine hg.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0≤2*(p:ℝ) by positivity)]
  have hpair:∀i j:It,∀o:FrameOrder,
      chord (rawPair432 G (actualOldLocalGaugeField432 g U) y i j o)≤32*(p:ℝ)^10*a:=by
    intro i j o
    rw [actualOldNativeRawSharedPairRectRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn p eP hLift]
    have heach:=actualOldNativeRectPairEach432 (actualOldLocalGaugeField432 g U) root p hpn o (eP i) (eP j)
    refine heach.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hlink (show 0≤(p:ℝ)^5 by positivity)]
  have hroot:∀i:It,∀o:FrameOrder,rawRoot432 G U y i o=rawPair432 G U y ((G).root y) i o:=by
    intro i o
    simp [rawRoot432,rawPair432,actualOldNativeRawSharedSiteGeometry432,T.rootLift]
  have hrootg:∀i:It,∀o:FrameOrder,rawRoot432 G (actualOldLocalGaugeField432 g U) y i o=
    rawPair432 G (actualOldLocalGaugeField432 g U) y ((G).root y) i o:=by
    intro i o
    simp [rawRoot432,rawPair432,actualOldNativeRawSharedSiteGeometry432,T.rootLift]
  intro i j o σ
  rw [hroot,hroot]
  have he:rawPair432 G (actualOldLocalGaugeField432 g U) y ((G).root y) i σ*
      rawPair432 G (actualOldLocalGaugeField432 g U) y i j o*
      (rawPair432 G (actualOldLocalGaugeField432 g U) y ((G).root y) j σ)⁻¹=
      g ((G).site y ((G).root y))*
        (rawPair432 G U y ((G).root y) i σ*rawPair432 G U y i j o*
        (rawPair432 G U y ((G).root y) j σ)⁻¹)*(g ((G).site y ((G).root y)))⁻¹:=by
    simp_rw [actualOldNativeSharedRawPairGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
    group
  have ht:=nativeChordMul
    (rawPair432 G (actualOldLocalGaugeField432 g U) y ((G).root y) i σ*
      rawPair432 G (actualOldLocalGaugeField432 g U) y i j o)
    ((rawPair432 G (actualOldLocalGaugeField432 g U) y ((G).root y) j σ)⁻¹)
  rw [he,chordConj,chordInv] at ht
  have hm:=nativeChordMul (rawPair432 G (actualOldLocalGaugeField432 g U) y ((G).root y) i σ)
    (rawPair432 G (actualOldLocalGaugeField432 g U) y i j o)
  have hsmall':96*(p:ℝ)^10*a<(G).δF:=hsmall
  linarith [hpair ((G).root y) i σ,hpair i j o,hpair ((G).root y) j σ,hsmall']

end
end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldNativeRectWeakOrderedFaceSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSharedWeakSiteOK432

#print axioms Step17Source.Occupied.Marked.actualOldNativeRectPairEach432
