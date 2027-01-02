import Step05ActualNativeLiftedRelativeDistance432

/-! Genuine finite common lifted rectangle for cross-period inverse
comparison. Every actual native site within the original sup-distance
radius belongs to the embedded finite window; outside is truly far.
No shortest-path guess or all-period matrix equality. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
abbrev RawTopNativeLiftWindow432(P:ℕ):Type:=Fin 4→Fin (2*P+1)
def rawTopNativeLiftWindowCoord432(P:ℕ)(z:RawTopNativeLiftWindow432 P):LiftVector:=
  fun i=>(z i).val-(P:ℤ)

theorem rawTopNativeLiftWindowCoordBound432(P:ℕ)(z:RawTopNativeLiftWindow432 P):
    ∀i,|rawTopNativeLiftWindowCoord432 P z i|≤(P:ℤ):=by
  intro i
  unfold rawTopNativeLiftWindowCoord432
  have h:((z i).val:ℤ)<(2*P+1:ℕ):=by exact_mod_cast (z i).isLt
  rw [abs_le]
  constructor <;> omega

theorem rawTopNativeLiftWindowCoordInj432(P:ℕ):Function.Injective (rawTopNativeLiftWindowCoord432 P):=by
  intro z w h
  funext i
  apply Fin.ext
  have hh:=congrFun h i
  change ((z i).val:ℤ)-(P:ℤ)=((w i).val:ℤ)-(P:ℤ) at hh
  omega

variable {n:ℕ}[NeZero n]
local instance liftWindowMetric:PseudoMetricSpace (NativeSite n):=nativeCoarseMetric n

def rawTopNativeLiftWindowEmbed432(P:ℕ)(hn:2*P<n):RawTopNativeLiftWindow432 P↪NativeSite n where
  toFun z:=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftWindowCoord432 P z))
  inj' z w h:=by
    apply rawTopNativeLiftWindowCoordInj432 P
    apply rawTopNativeLiftSiteNoAlias432 P hn _ _ (rawTopNativeLiftWindowCoordBound432 P z) (rawTopNativeLiftWindowCoordBound432 P w)
    change toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftWindowCoord432 P z))=
      toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftWindowCoord432 P w)) at h
    rw [rawTopNativeLiftedNativeCoord432,rawTopNativeLiftedNativeCoord432] at h
    exact congrArg actualA0OriginalNativeSiteOfCoord432 h

theorem rawTopNativeLiftWindowCoversBall432(P:ℕ)(hn:2*P<n)(y:NativeSite n)
    (hy:dist (0:NativeSite n) y≤P):∃z:RawTopNativeLiftWindow432 P,rawTopNativeLiftWindowEmbed432 P hn z=y:=by
  let d:=XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (0:NativeSite n) y
  change (d:ℝ)≤(P:ℝ) at hy
  have hd:d≤P:=by exact_mod_cast hy
  obtain ⟨w,hw,hW⟩:=XuGap.ActualNativeFaceSelectorBall851.nativeSupSpec (0:NativeSite n) y
  have hp(i:Fin 4):|w i|≤(P:ℤ):=(hW i).trans (by exact_mod_cast hd)
  let z:RawTopNativeLiftWindow432 P:=fun i=>⟨(w i+(P:ℤ)).toNat,by
    have h:=abs_le.mp (hp i)
    omega⟩
  have hz:rawTopNativeLiftWindowCoord432 P z=w:=by
    funext i
    have h:=abs_le.mp (hp i)
    change (((w i+(P:ℤ)).toNat:ℕ):ℤ)-(P:ℤ)=w i
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  refine ⟨z,?_⟩
  change toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) (rawTopNativeLiftWindowCoord432 P z))=y
  rw [hz,rawTopNativeLiftedNativeCoord432]
  funext i
  have hh:=congrFun hw i
  change (0:ZMod n)+(w i:ZMod n)=y i at hh
  simpa only [zero_add] using hh

theorem rawTopNativeLiftWindowOutsideFar432(P:ℕ)(hn:2*P<n)(y:NativeSite n)
    (hy:∀z:RawTopNativeLiftWindow432 P,rawTopNativeLiftWindowEmbed432 P hn z≠y):
    (P:ℝ)<dist (0:NativeSite n) y:=by
  by_contra! h
  obtain ⟨z,hz⟩:=rawTopNativeLiftWindowCoversBall432 P hn y h
  exact hy z hz

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftWindowCoversBall432
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftWindowOutsideFar432
