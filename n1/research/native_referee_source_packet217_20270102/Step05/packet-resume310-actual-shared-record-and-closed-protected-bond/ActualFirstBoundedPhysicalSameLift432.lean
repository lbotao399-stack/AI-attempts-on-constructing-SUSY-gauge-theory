import Step05ActualNativeLiftedBasisNoAlias432

/-! Equal true native endpoint forces equal signed cover lift only
when both actual route lengths fit within strictly less than half
the physical period. This is the finite large-period nonalias receipt
for the actual compound tree root path vs its true 2L coarse connector. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualFirstSignedNetLength432(p:List Step)(i:Fin 4):
    |signedNet p i|≤(p.length:ℤ):=by
  unfold signedNet
  have hp:((p.count (.inl i)):ℤ)≤(p.length:ℤ):=by exact_mod_cast List.count_le_length (a:=(Sum.inl i:Step)) (l:=p)
  have hn:((p.count (.inr i)):ℤ)≤(p.length:ℤ):=by exact_mod_cast List.count_le_length (a:=(Sum.inr i:Step)) (l:=p)
  rw [abs_le]
  constructor <;> omega

theorem actualFirstBoundedEndpointSameLift432(P:ℕ)(hP:2*P<n)(x:Site n)(p q:List Step)
    (hp:p.length≤P)(hq:q.length≤P)(he:endSigned x p=endSigned x q):
    SameLift p q:=by
  have hc(k:Fin 4):(signedNet p k:ZMod n)=(signedNet q k:ZMod n):=by
    have h:=congrArg (fun y=>actualA0OriginalNativeSiteCoord432 y k) he
    rw [actualA0OriginalNativeSignedEndCoord432,actualA0OriginalNativeSignedEndCoord432] at h
    exact add_left_cancel h
  have hsite:rawTopNativePeriodizeLiftSite432 (n:=n) (signedNet p)=
      rawTopNativePeriodizeLiftSite432 (n:=n) (signedNet q):=by
    unfold rawTopNativePeriodizeLiftSite432
    congr 1
    funext k;exact hc k
  have hv:=rawTopNativeLiftSiteNoAlias432 P hP (signedNet p) (signedNet q)
    (fun k=>(actualFirstSignedNetLength432 p k).trans (by exact_mod_cast hp))
    (fun k=>(actualFirstSignedNetLength432 q k).trans (by exact_mod_cast hq)) hsite
  intro k
  have hh:=congrFun hv k
  unfold signedNet at hh
  omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstBoundedEndpointSameLift432
