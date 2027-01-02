import Step05ActualNativeA0LiftedPeriodEntry432
import Step05ActualNativeJointCellEquiv432
import Step05ActualNativeLiftedRelativeDistance432

/-! Populate the physical A0 entry parent/residue with the true
original uncut centered physical cell bijection. The periodized
integer lift is the actual native coarse site, no arbitrary
registration or fitted read. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeA0PhysicalLiftedCellPeriodEntry432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(r:HistAlias step.L)(y z:LiftVector)(i j:Fin 4)(c:Fin 3):
    let cy:=rawTopNativePeriodizeLiftSite432 (n:=M.val) y
    let C:=actualOldUncutPhysicalCellEquiv432 step.L step.hL hNM
    let x:=C.symm (cy,r)
    rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step (.inl ((x,i),c))
      ((rawTopNativePeriodizeLiftSite432 (n:=M.val) (y+z),j),c)=
      ∑'w:LiftVector,if rawTopNativePeriodizeLiftSite432 (n:=M.val) w=
        rawTopNativePeriodizeLiftSite432 (n:=M.val) z then
        actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j w else 0:=by
  intro cy C x
  have h:C x=(cy,r):=C.apply_symm_apply _
  have hr:actualA0OriginalNativeRegisteredResidue432 step x=r:=congrArg Prod.snd h
  have hp:nativeCenteredParent (m:=M.val) step.L x=toNativeSite cy:=by
    have hh:=congrArg (fun z:Site M.val×MidResidue step.L=>actualOldNativeSiteEquiv432 M z.1) h
    change actualOldNativeSiteEquiv432 M ((actualOldNativeSiteEquiv432 M).symm
      (nativeCenteredParent (m:=M.val) step.L x))=toNativeSite cy at hh
    simpa using hh
  have hpc:actualA0OriginalNativeRegisteredParent432 (M:=M) step x=(fun a=>(y a:ZMod M.val)):=by
    change nativeCenteredParent (m:=M.val) step.L x=_
    rw [hp]
    exact rawTopNativeLiftedNativeCoord432 y
  exact rawTopNativeA0PhysicalLiftedPeriodEntry432 steps step x r y z hpc hr i j c
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0PhysicalLiftedCellPeriodEntry432
