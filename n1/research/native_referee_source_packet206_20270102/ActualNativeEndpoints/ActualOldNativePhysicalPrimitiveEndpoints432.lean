import ActualOldNativePathEndpointMod432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualOldNativeBareBlockEndpoint432(A:Op n)(rad:ℕ)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativePathEndpointMod432 (actualOldNativeBarePhysicalBlockBank432 A rad rm 1 a)
      (fun i=>toNativeSite i.1) (fun j=>toNativeSite j.1):=by
  intro i j p hp μ
  change toNativeSite j.1 μ=toNativeSite i.1 μ+(((1:ℤ)*(toNativeSite j.1 μ-toNativeSite i.1 μ).valMinAbs:ℤ):ZMod n)
  rw [one_mul,ZMod.coe_valMinAbs]
  abel

theorem actualOldNativeSmoothEndpoint432(L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativePathEndpointMod432 (actualOldNativeSmoothColorColumn432 L hL hn U cut rm a)
      (fun i=>toNativeSite i.1) (fun j=>toNativeSite (fineCenter L hL hn j.1)):=by
  intro i j p hp μ
  have h:endSigned i.1 (actualOldNativeSmoothPathRoute432 L p)=fineCenter L hL hn j.1 ∧ i.2=j.2:=by
    by_contra h
    exact hp (by simp [actualOldNativeSmoothColorColumn432,h])
  change actualOldNativeCoord432 (fineCenter L hL hn j.1) μ=
    actualOldNativeCoord432 i.1 μ+(actualOldNativeSmoothTotalOffset432 L p.1 μ:ZMod n)
  rw [←h.1]
  rw [actualOldNativeCoordEndSigned432]
  unfold actualOldNativeSmoothPathRoute432
  rw [actualOrderedLiftNet]

theorem actualOldNativeFineCenterScaledEndpoint432(L:ℕ)(hL:0<L)(hn:n=L*m)(x y:Site m)(d:LiftVector)
    (h:∀μ,actualOldNativeCoord432 y μ=actualOldNativeCoord432 x μ+(d μ:ZMod m))(μ:Fin 4):
    toNativeSite (fineCenter L hL hn y) μ=toNativeSite (fineCenter L hL hn x) μ+(((L:ℤ)*d μ:ℤ):ZMod n):=by
  have he:=h μ
  unfold actualOldNativeCoord432 at he
  have hm: (m:ℤ)∣((coord x μ).val:ℤ)+d μ-((coord y μ).val:ℤ):=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [←he,sub_self]
  have hN:(n:ℤ)∣(L:ℤ)*(((coord x μ).val:ℤ)+d μ-((coord y μ).val:ℤ)):=by
    obtain ⟨k,hk⟩:=hm
    refine ⟨k,?_⟩
    rw [hk,hn,Nat.cast_mul]
    ring
  have h0:(((L:ℤ)*(((coord x μ).val:ℤ)+d μ-((coord y μ).val:ℤ)):ℤ):ZMod n)=0:=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hN
  unfold toNativeSite
  rw [fineCenterCoord,fineCenterCoord]
  push_cast at h0 ⊢
  linear_combination -h0

theorem actualOldNativeBandTransportEndpoint432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (F:LiftVector→Fin 4→Fin 4→ℂ)(U:Config m)(cut:NativeSite m)(rm:Link m→List Read)(a:ℝ):
    ActualOldNativePathEndpointMod432 (actualOldNativeBandTransport432 F U cut rm L a)
      (fun i=>toNativeSite (fineCenter L hL hn i.1)) (fun j=>toNativeSite (fineCenter L hL hn j.1)):=by
  intro i j p hp μ
  have h:endSigned i.1 (actualOldNativeBandRoute432 p)=j.1:=by
    by_contra h; exact hp (by simp [actualOldNativeBandTransport432,h])
  apply actualOldNativeFineCenterScaledEndpoint432 L hL hn i.1 j.1 p.1 _ μ
  intro k
  rw [←h,actualOldNativeCoordEndSigned432]
  unfold actualOldNativeBandRoute432
  rw [actualOrderedLiftNet]
theorem actualOldNativeBandErrorEndpoint432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (F:LiftVector→Fin 4→Fin 4→ℂ)(U:Config m)(cut:NativeSite m)(η K:ℝ)(rm:Link m→List Read)(a:ℝ):
    ActualOldNativePathEndpointMod432 (actualOldNativeBandError432 F U cut η K rm L a)
      (fun i=>toNativeSite (fineCenter L hL hn i.1)) (fun j=>toNativeSite (fineCenter L hL hn j.1)):=by
  intro i j p hp μ
  have h:endSigned i.1 (actualOldNativeBandJoinedRoute432 p.1)=j.1:=by
    by_contra h; exact hp (by simp [actualOldNativeBandError432,h])
  apply actualOldNativeFineCenterScaledEndpoint432 L hL hn i.1 j.1 (actualOldNativeBandTotalLift432 p.1) _ μ
  intro k
  rw [←h,actualOldNativeCoordEndSigned432]
  simp [actualOldNativeBandJoinedRoute432,actualOldNativeBandRoute432,actualOldNativeBandTotalLift432,signedNet_append,actualOrderedLiftNet]

theorem actualOldNativeCorrectorEndpoint432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (ζ:ℂ)(U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualOldNativePathEndpointMod432 (actualOldNativeCompressionCorrector432 W L hW hL hn ζ U cut rm a)
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun j=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn j)):=by
  intro i j p hp μ
  have h:endSigned (actualOldNativeCompressionFineSite432 L hL hn i)
      (canonicalRoute (actualOldNativeCompressionLift432 L hL i j p))=
      actualOldNativeCompressionFineSite432 L hL hn j:=by
    by_contra h; exact hp (by simp [actualOldNativeCompressionCorrector432,h])
  change actualOldNativeCoord432 (actualOldNativeCompressionFineSite432 L hL hn j) μ=_
  rw [←h,actualOldNativeCoordEndSigned432,canonicalRoute_net]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineCenterScaledEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectorEndpoint432
