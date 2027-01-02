import ActualOldOccupiedPhysicalGuardedPrior432
import ActualIntrinsicTracePhysicalChartJan02

/-! Direct old guarded prior on the actual intrinsic local
chart. E multiplicities are the original local selected
numbered copies (same-exponent root ensures all belong
together). Ambient prior K keys not selected in this local
component are not physical read inputs; totalize only the
unused guard fields there by empty sets. No fake outside
IndependentSource, global branch, or numerical prior zeroing. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}{I RR E K:Type}
 [Fintype I][DecidableEq I][Fintype RR][DecidableEq E][DecidableEq K]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)(mult:E→ℕ)(Klocal:Finset K)
local notation "Copy"=>Σe:E,Fin(mult e)
local notation "Used"=>A.used

structure ActualIntrinsicPriorGuardJan02 where
  ESupport:Copy→Finset (Site N.val)
  Ehard:Copy→Finset (Link N.val)
  Eint:Copy→Finset (Link N.val)
  remote:Copy→Bool
  variant:Copy→ActualOldOccupiedEVariant432
  valid:∀c,actualOldOccupiedEVariantValid432 (remote c) (variant c)
  KSupport:↥Klocal→Finset (Site N.val)
  KFlags:↥Klocal→Finset (Site N.val)
  KFlagsSub:∀k,KFlags k⊆KSupport k
  Khard:↥Klocal→Finset (Link N.val)
  EhardUsed:∀c e,e∈Ehard c→∀i:I,(A.w.loc i).1=e→i∈Used
  EintUsed:∀c e,e∈Eint c→∀i:I,(A.w.loc i).1=e→i∈Used
  KhardUsed:∀k e,e∈Khard k→∀i:I,(A.w.loc i).1=e→i∈Used

variable (R:ActualIntrinsicPriorGuardJan02 A mult Klocal)

def actualIntrinsicPriorGuardGeometryJan02:
    ActualOldOccupiedPriorGuardGeometry432 A mult (K:=K) where
  ESupport:=R.ESupport
  Ehard:=R.Ehard
  Eint:=R.Eint
  remote:=R.remote
  variant:=R.variant
  valid:=R.valid
  KSupport:=fun k=>if h:k∈Klocal then R.KSupport ⟨k,h⟩ else ∅
  KFlags:=fun k=>if h:k∈Klocal then R.KFlags ⟨k,h⟩ else ∅
  KFlagsSub:=by
    intro k
    by_cases hk:k∈Klocal
    · simpa [hk] using R.KFlagsSub ⟨k,hk⟩
    · simp [hk]
  Khard:=fun k=>if h:k∈Klocal then R.Khard ⟨k,h⟩ else ∅
  EhardUsed:=R.EhardUsed
  EintUsed:=R.EintUsed
  KhardUsed:=by
    intro k e he i hi
    by_cases hk:k∈Klocal
    · exact R.KhardUsed ⟨k,hk⟩ e (by simpa [hk] using he) i hi
    · simp [hk] at he

/-- Original local guarded K uses exactly its historical X,D
and current complete hard read roster. No outside value of
the totalized proof-only guard enters this selected role. -/
theorem actualIntrinsicPriorKGuardJan02(k:↥Klocal):
    (actualIntrinsicPriorGuardGeometryJan02 A mult Klocal R).KSupport k.val=R.KSupport k∧
    (actualIntrinsicPriorGuardGeometryJan02 A mult Klocal R).KFlags k.val=R.KFlags k∧
    (actualIntrinsicPriorGuardGeometryJan02 A mult Klocal R).Khard k.val=R.Khard k:=by
  simp [actualIntrinsicPriorGuardGeometryJan02,k.property]

end
end Step17Source.Occupied.Marked
