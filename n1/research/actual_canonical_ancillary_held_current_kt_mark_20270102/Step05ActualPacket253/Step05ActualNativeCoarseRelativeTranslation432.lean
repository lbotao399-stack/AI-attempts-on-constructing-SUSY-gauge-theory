import Step05ActualNativeLiftedRelativeDistance432
import Step05ActualNativeSymRootedAnchoredMass432

/-! Exact original native periodic minimum displacement does not
change under a common translation. Translate actual coarse stored
link/color labels without changing the physical relative weight. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
variable {n:ℕ}[NeZero n]
local instance relativeTranslateMetric:PseudoMetricSpace (NativeSite n):=nativeCoarseMetric n

theorem rawTopNativeCoarseSupTranslate432(x y t:NativeSite n):
    dist (fun i=>x i+t i) (fun i=>y i+t i)=dist x y:=by
  classical
  change (nativeSupDist (fun i=>x i+t i) (fun i=>y i+t i):ℝ)=nativeSupDist x y
  congr 1
  apply le_antisymm
  · obtain ⟨r,hr,hR⟩:=nativeSupSpec x y
    apply Nat.find_min' (existsRadius (fun i=>x i+t i) (fun i=>y i+t i))
    refine ⟨r,?_,hR⟩
    funext i
    have hh:=congrFun hr i
    change x i+(r i:ZMod n)=y i at hh
    change x i+t i+(r i:ZMod n)=y i+t i
    calc _=(x i+(r i:ZMod n))+t i:=by ac_rfl
         _=_:=by rw [hh]
  · obtain ⟨r,hr,hR⟩:=nativeSupSpec (fun i=>x i+t i) (fun i=>y i+t i)
    apply Nat.find_min' (existsRadius x y)
    refine ⟨r,?_,hR⟩
    funext i
    have hh:=congrFun hr i
    change x i+t i+(r i:ZMod n)=y i+t i at hh
    change x i+(r i:ZMod n)=y i
    apply add_right_cancel (b:=t i)
    calc x i+(r i:ZMod n)+t i=x i+t i+(r i:ZMod n):=by ac_rfl
         _=_:=hh

def rawTopNativeTranslateCoarseSlot432(t:NativeSite n):RawTopNativePhysicalJetSlot432 n≃RawTopNativePhysicalJetSlot432 n where
  toFun q:=((actualA0OriginalNativeSiteOfCoord432 (fun i=>actualA0OriginalNativeSiteCoord432 q.1.1 i+t i),q.1.2),q.2)
  invFun q:=((actualA0OriginalNativeSiteOfCoord432 (fun i=>actualA0OriginalNativeSiteCoord432 q.1.1 i-t i),q.1.2),q.2)
  left_inv q:=by
    rcases q with ⟨⟨x,j⟩,c⟩
    simp only [actualA0OriginalNativeCoordSite432,add_sub_cancel_right,actualA0OriginalNativeSiteCoordInv432]
  right_inv q:=by
    rcases q with ⟨⟨x,j⟩,c⟩
    simp only [actualA0OriginalNativeCoordSite432,sub_add_cancel,actualA0OriginalNativeSiteCoordInv432]

theorem rawTopNativeTranslateCoarseSlotAnchor432(t:NativeSite n)(q:RawTopNativePhysicalJetSlot432 n):
    toNativeSite ((rawTopNativeTranslateCoarseSlot432 t q).1.1)=fun i=>toNativeSite q.1.1 i+t i:=by
  have he(x:XuGap.ActualFiniteSU2OverlapU01.Site n):toNativeSite x=actualA0OriginalNativeSiteCoord432 x:=by
    funext i
    unfold toNativeSite
    rw [←actualA0OriginalNativeCoordinateVal432]
    exact ZMod.natCast_zmod_val _
  rw [he,he]
  unfold rawTopNativeTranslateCoarseSlot432
  simp only [Equiv.coe_fn_mk,actualA0OriginalNativeCoordSite432]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseSupTranslate432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTranslateCoarseSlotAnchor432
