import Step05ActualNativeGaugeLiftedCell432
import ActualOldNativeFineCenterCore432

/-! The literal physical fineCenter has the integer lift L*y even
when a fixed coarse coordinate y is negative or crosses the seam. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable {N M:ℕ+}
local instance fineLiftN:NeZero N.val:=⟨N.ne_zero⟩
local instance fineLiftM:NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}

theorem rawTopNativeFineCenterLifted432(y:LiftVector):
    fineCenter step.L step.hL hNM (rawTopNativePeriodizeLiftSite432 (n:=M.val) y)=
      rawTopNativePeriodizeLiftSite432 (n:=N.val) (fun i=>(step.L:ℤ)*y i):=by
  apply (actualOldNativeSiteEquiv432 N).injective
  change toNativeSite _=toNativeSite _
  rw [rawTopNativeLiftedNativeCoord432]
  funext i
  change ((coord (fineCenter step.L step.hL hNM (rawTopNativePeriodizeLiftSite432 (n:=M.val) y)) i).val:ZMod N.val)=_
  rw [fineCenterCoord]
  have hy:=congrFun (rawTopNativeLiftedNativeCoord432 (n:=M.val) y) i
  change ((coord (rawTopNativePeriodizeLiftSite432 (n:=M.val) y) i).val:ZMod M.val)=(y i:ZMod M.val) at hy
  rw [←Int.cast_natCast,ZMod.intCast_eq_intCast_iff_dvd_sub] at hy
  obtain ⟨d,hd⟩:=hy
  have hN:(N.val:ℤ)=(step.L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
  have he:((step.L*(coord (rawTopNativePeriodizeLiftSite432 (n:=M.val) y) i).val:ℕ):ℤ)=
      (step.L:ℤ)*y i-(N.val:ℤ)*d:=by
    rw [Nat.cast_mul,hN]
    linear_combination -(step.L:ℤ)*hd
  have hc:=congrArg (fun z:ℤ=>(z:ZMod N.val)) he
  simpa only [Int.cast_natCast,Int.cast_sub,Int.cast_mul,ZMod.natCast_self,zero_mul,sub_zero] using hc
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineCenterLifted432
