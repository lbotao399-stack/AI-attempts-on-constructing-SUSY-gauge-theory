import ActualOldThreeListRawCanonicalCharge432
import ActualOldMarkedBranchPreSum432

/-! Actual first true raw equation/marked follower branch:
read its genuine canonical raw roster, original prior signed
basis and complete comparison basis. Every live assigned
output has their summed physical charge. The equation/follower
entire source population and homogeneous input factor are separate. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualPathMatrixWickRead851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{Read:Type}{k:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]

theorem actualOldMarkedBranchInputCharge432 {x:Site N.val}
    (B:ActualOldMarkedPathBranch (k:=k) x):
    ((List.finRange _).map (fun i=>actualOldPhysicalInputCharge432 (actualOldMarkedBranchKey B i))).sum=
      (((actualOldEquationPathWord x B.q++B.follower).map (fun i=>
        if actualOldNativeChiralSide432 i then (1:ZMod 4) else -1)).sum+
        (B.old.map actualOldSignedCharge432).sum)+(B.comparison.map actualOldSignedCharge432).sum:=by
  unfold actualOldMarkedBranchKey
  rw [actualOldThreeListKeyCharge432,actualOldRawCanonicalCharge432 _ _ _ B.canonical]

theorem actualOldMarkedBranchAssignedCharge432 {x:Site N.val}
    (B:ActualOldMarkedPathBranch (k:=k) x)
    (W:ActualOldResolvedWick432 N M Read)
    (hPlus:∀i j,actualOldNativeChiralSide432 i=false→∀p:W.Pplus.bank.Path i j,W.Pplus.bank.coef i j p=0)
    (hMinus:∀i j,actualOldNativeChiralSide432 i=true→∀p:W.Pminus.bank.Path i j,W.Pminus.bank.coef i j p=0)
    (h:ℝ)(t q:ZMod 4)
    (hInput:((actualOldEquationPathWord x B.q++B.follower).map
      (fun i=>if actualOldNativeChiralSide432 i then (1:ZMod 4) else -1)).sum=q)
    (hOld:(B.old.map actualOldSignedCharge432).sum=t)
    (hComp:(B.comparison.map actualOldSignedCharge432).sum=0)
    (d:ActualPhysicalAssignment (actualOldMarkedBranchKey B)
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank)
    (G:OldInheritedExt432 M.val)(hG:actualOldExteriorCharge432 actualOldSignedCharge432 0 G)
    (c:ℂ):
    actualOldExteriorCharge432 actualOldSignedCharge432 (q+t)
      (c • (G*actualPathAssignmentVector (actualOldMarkedBranchKey B)
        (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank h d)):=by
  have hd:actualOldExteriorCharge432 actualOldSignedCharge432 (q+t)
    (actualPathAssignmentVector (actualOldMarkedBranchKey B)
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank h d):=by
    intro out hn
    rw [actualPathAssignmentVector_coeff] at hn
    have he:=actualOldNativeSelectedAssignmentCharge432 W hPlus hMinus (actualOldMarkedBranchKey B) d h out hn
    rw [actualOldMarkedBranchInputCharge432 B,hInput,hOld,hComp,add_zero] at he
    exact he
  simpa only [zero_add] using
    actualOldExteriorChargeSmul432 actualOldSignedCharge432 _ c _
      (actualOldExteriorChargeMul432 actualOldSignedCharge432 0 (q+t) _ _ hG hd)

end
end Step17Source.Occupied.Marked
