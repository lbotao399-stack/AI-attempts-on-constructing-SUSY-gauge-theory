import Step05ActualNativeA0PhysicalRootKernel432
import Step05ActualNativeLiftedCoverPointLimit432

/-! Original physical A0 entry is the exact periodized same integer
cover kernel at the registered parent and residue. This is not a
new fitted coefficient. Actual cell registration supplies the
parent/residue identities for a placed lifted fine link. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeA0PhysicalLiftedPeriodEntry432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (x:Site N.val)(r:HistAlias step.L)(y z:LiftVector)
    (hParent:actualA0OriginalNativeRegisteredParent432 (M:=M) step x=(fun a=>(y a:ZMod M.val)))
    (hResidue:actualA0OriginalNativeRegisteredResidue432 step x=r)(i j:Fin 4)(c:Fin 3):
    rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step (.inl ((x,i),c))
      ((rawTopNativePeriodizeLiftSite432 (n:=M.val) (y+z),j),c)=
      ∑'w:LiftVector,if rawTopNativePeriodizeLiftSite432 (n:=M.val) w=
        rawTopNativePeriodizeLiftSite432 (n:=M.val) z then
        actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j w else 0:=by
  classical
  unfold rawTopNativeA0PhysicalRootMatrix432
  apply tsum_congr
  intro w
  unfold rawTopNativeA0PhysicalRootLeaf432
  simp only [and_true,hResidue]
  have h:rawTopNativeA0PhysicalEndpoint432 (M:=M) step x w=
      rawTopNativePeriodizeLiftSite432 (n:=M.val) (y+z)↔
      rawTopNativePeriodizeLiftSite432 (n:=M.val) w=rawTopNativePeriodizeLiftSite432 (n:=M.val) z:=by
    unfold rawTopNativeA0PhysicalEndpoint432 rawTopNativePeriodizeLiftSite432
    rw [hParent]
    let E:=actualA0OriginalNativeSiteOfCoord432 (n:=M.val)
    have hE:Function.Injective E:=Function.LeftInverse.injective actualA0OriginalNativeCoordSite432
    rw [hE.eq_iff,hE.eq_iff]
    constructor
    · intro h
      funext a
      have hh:=congrFun h a
      simp only [Pi.add_apply,Int.cast_add] at hh
      exact add_left_cancel hh
    · intro h
      funext a
      simp only [Pi.add_apply,Int.cast_add]
      rw [congrFun h a]
  by_cases hw:rawTopNativePeriodizeLiftSite432 (n:=M.val) w=rawTopNativePeriodizeLiftSite432 (n:=M.val) z
  · rw [if_pos hw,if_pos (h.mpr hw)]
  · rw [if_neg hw,if_neg (fun h₁=>hw (h.mp h₁))]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0PhysicalLiftedPeriodEntry432
