import Step05ActualNativeGaugePhysicalWindow432
import Step05ActualNativeG0LiftedStencil432
import ActualOldUncutPhysicalAliasWaveCoreUnified432

/-! Exact fine lifted coordinate of the same original centered coarse
cell and every residue. The integer coordinate is L y + r - center,
not a different fine registration. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {N M:ℕ+}
local instance gaugeCellN:NeZero N.val:=⟨N.ne_zero⟩
local instance gaugeCellM:NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}

def rawTopNativeGaugeLiftedCellCoord432(L:ℕ)(y:LiftVector)(r:MidResidue L):LiftVector:=
  fun i=>(L:ℤ)*y i+actualCenteredMidResidue L r i

theorem rawTopNativeGaugeLiftedCell432(y:LiftVector)(r:MidResidue step.L)(c:Fin 3):
    (rawTopNativeGaugeCellEquiv432 (hNM:=hNM)).symm
      (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y),r,c)=
    rawTopNativeLiftedGaugeSlot432 N (rawTopNativeGaugeLiftedCellCoord432 step.L y r) c:=by
  let C:=actualOldUncutPhysicalCellEquiv432 step.L step.hL hNM
  let x:=C.symm (rawTopNativePeriodizeLiftSite432 (n:=M.val) y,r)
  have h:C x=(rawTopNativePeriodizeLiftSite432 (n:=M.val) y,r):=C.apply_symm_apply _
  have hr:registeredResidue step.L step.hL x=r:=congrArg Prod.snd h
  have hp:nativeCenteredParent (m:=M.val) step.L x=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y):=by
    have hh:=congrArg (fun z:Site M.val×MidResidue step.L=>actualOldNativeSiteEquiv432 M z.1) h
    change actualOldNativeSiteEquiv432 M ((actualOldNativeSiteEquiv432 M).symm
      (nativeCenteredParent (m:=M.val) step.L x))=_ at hh
    rw [Equiv.apply_symm_apply] at hh
    change nativeCenteredParent (m:=M.val) step.L x=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y) at hh
    exact hh
  rw [rawTopNativeLiftedNativeCoord432] at hp
  have he:x=rawTopNativePeriodizeLiftSite432 (n:=N.val) (rawTopNativeGaugeLiftedCellCoord432 step.L y r):=by
    have hNative:toNativeSite x=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=N.val)
      (rawTopNativeGaugeLiftedCellCoord432 step.L y r)):=by
      rw [rawTopNativeLiftedNativeCoord432]
      funext i
      obtain ⟨d,hd⟩:=actualOldFineCenteredParentLift432 step.L step.hL hNM x i
      have hpi:((nativeCenteredParent (m:=M.val) step.L x i).val:ZMod M.val)=(y i:ZMod M.val):=by
        rw [ZMod.natCast_zmod_val]
        exact congrFun hp i
      rw [←Int.cast_natCast,ZMod.intCast_eq_intCast_iff_dvd_sub] at hpi
      obtain ⟨k,hk⟩:=hpi
      have hLZ:(N.val:ℤ)=(step.L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
      rw [hr] at hd
      have heq:((coord x i).val:ℤ)=rawTopNativeGaugeLiftedCellCoord432 step.L y r i+
          (N.val:ℤ)*(d-k):=by
        unfold rawTopNativeGaugeLiftedCellCoord432
        rw [hLZ] at hd ⊢
        linear_combination hd -(step.L:ℤ)*hk
      have heqC:=congrArg (fun z:ℤ=>(z:ZMod N.val)) heq
      change ((coord x i).val:ZMod N.val)=_
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_self,zero_mul,add_zero] using heqC
    exact (actualOldNativeSiteEquiv432 N).injective hNative
  change (C.symm ((actualOldNativeSiteEquiv432 M).symm
    (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y)),r),c)=_
  rw [show toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y)=
      actualOldNativeSiteEquiv432 M (rawTopNativePeriodizeLiftSite432 (n:=M.val) y) by rfl,
    Equiv.symm_apply_apply]
  exact Prod.ext he rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeLiftedCell432
