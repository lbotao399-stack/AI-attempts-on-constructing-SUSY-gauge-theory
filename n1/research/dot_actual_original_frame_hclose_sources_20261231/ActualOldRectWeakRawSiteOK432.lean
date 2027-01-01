import ActualOldRawTaggedLocalBoxPhysical432

/-! Weak literal raw site test from actual local rectangle face cap, without
assuming globally weak selected field or any particular minimum. All 24
orders are protected by the same common axial gauge comparison. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)
local notation "Lift" => (T.sites actualFirstIdentityChannel432).lift
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn

theorem actualOldRectWeakOrderedFaceSum432(U:Config N.val)(root:Site N.val)(p:ℕ)(a:ℝ)(ha:0≤a)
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
      · rw [actualOldNativePlaquetteGroupSwap432,nativeChordInv]
        exact hFace ⟨(f,j,i),hj,h.2.2,h.2.1⟩
    · exact ha
  calc
    _≤∑i:Fin 4,∑j:Fin 4,∑f:ActualStationaryRectPoint432 p,a:=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>Finset.sum_le_sum
        (fun f _=>hval i j f)))
    _= _:=by simp [ActualStationaryRectPoint432,Finset.sum_const,nsmul_eq_mul,Fintype.card_fun];ring

variable (p:ℕ)(eP:It≃ActualOldFramePatchIndex432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=Lift i)

theorem actualOldRawSharedWeakSiteOK432(hp:0<p)(hpn:p≤N.val)(U:Config N.val)
    (y:Site M.val)(a:ℝ)(ha:0≤a)(hsmall:96*(p:ℝ)^10*a<δF)
    (hFace:∀f:ActualOldRectInternalSortedFace432 p,
      chord (plaquetteGroup U (actualOldFramePatchSite432
        (fineCenter step.L step.hL hNM y) p f.val.1) f.val.2.1 f.val.2.2)≤a):
    rawSiteOK432 G U y:=by
  classical
  let root:=fineCenter step.L step.hL hNM y
  obtain ⟨g,hg⟩:=actualOldRectCommonAxialGaugeBound432 U root p hp hpn (Equiv.refl _)
  have hb:=actualOldRectWeakOrderedFaceSum432 U root p a ha hFace
  have hlink:(∑e∈actualOldRectInternalLinkSet432 root p,chord (gaugeFrame g U e))≤32*(p:ℝ)^5*a:=by
    refine hg.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0≤2*(p:ℝ) by positivity)]
  have hpair:∀i j:It,∀o:FrameOrder,
      chord (rawPair432 G (gaugeFrame g U) y i j o)≤32*(p:ℝ)^10*a:=by
    intro i j o
    rw [actualOldRawSharedPairRectRead432 T axialDecode member decode δF δQ Cn p eP hLift]
    have htotal:=actualOldNativeRectPairChordTotal432 (gaugeFrame g U) root p o
    have hs:chord (signedTransport (gaugeFrame g U) (actualOldFramePatchSite432 root p (eP i))
        (actualOldFramePatchPath432 p o (eP i) (eP j)))≤
        ∑a':ActualStationaryRectPoint432 p,∑b':ActualStationaryRectPoint432 p,
          chord (signedTransport (gaugeFrame g U) (actualOldFramePatchSite432 root p a')
            (actualOldFramePatchPath432 p o a' b')):=by
      exact (Finset.single_le_sum (fun _ _=>Real.sqrt_nonneg _) (Finset.mem_univ (eP j))).trans
        (Finset.single_le_sum (fun _ _=>Finset.sum_nonneg (fun _ _=>Real.sqrt_nonneg _))
          (Finset.mem_univ (eP i)))
    refine hs.trans (htotal.trans ?_)
    have he:(∑x:ActualStationaryRectPoint432 p,∑i:Fin 4,
        actualOldRectInternalPrice432 p (fun x i=>chord (gaugeFrame g U
          (actualOldFramePatchSite432 root p x,i))) x i)=
        ∑e∈actualOldRectInternalLinkSet432 root p,chord (gaugeFrame g U e):=by
      rw [actualOldRectInternalLinkSetSum432 _ _ _ hpn]
      simp [actualOldRectInternalPrice432,ActualOldRectInternalEdgeIndex432,
        actualOldRectInternalLinkRead432,Fintype.sum_subtype,Fintype.sum_prod_type]
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hlink (show 0≤(p:ℝ)^5 by positivity)]
  have hroot:∀i:It,∀o:FrameOrder,rawRoot432 G U y i o=rawPair432 G U y (G.root y) i o:=rfl
  have hrootg:∀i:It,∀o:FrameOrder,rawRoot432 G (gaugeFrame g U) y i o=
    rawPair432 G (gaugeFrame g U) y (G.root y) i o:=rfl
  intro i j o σ
  rw [hroot,hroot]
  have he:rawPair432 G (gaugeFrame g U) y (G.root y) i σ*
      rawPair432 G (gaugeFrame g U) y i j o*
      (rawPair432 G (gaugeFrame g U) y (G.root y) j σ)⁻¹=
      g (G.site y (G.root y))*
        (rawPair432 G U y (G.root y) i σ*rawPair432 G U y i j o*
        (rawPair432 G U y (G.root y) j σ)⁻¹)*(g (G.site y (G.root y)))⁻¹:=by
    simp_rw [actualOldRawSharedPairGauge432 T axialDecode member decode δF δQ Cn]
    group
  have ht:=nativeChordMul
    (rawPair432 G (gaugeFrame g U) y (G.root y) i σ*
      rawPair432 G (gaugeFrame g U) y i j o)
    ((rawPair432 G (gaugeFrame g U) y (G.root y) j σ)⁻¹)
  rw [he,nativeChordConjugate,nativeChordInv] at ht
  have hm:=nativeChordMul (rawPair432 G (gaugeFrame g U) y (G.root y) i σ)
    (rawPair432 G (gaugeFrame g U) y i j o)
  linarith [hpair (G.root y) i σ,hpair i j o,hpair (G.root y) j σ]

end
end Step17Source.Occupied.Marked
