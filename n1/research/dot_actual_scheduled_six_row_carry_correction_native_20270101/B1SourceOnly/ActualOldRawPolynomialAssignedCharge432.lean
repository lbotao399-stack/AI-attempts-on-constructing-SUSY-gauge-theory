import ActualOldThreeListRawCanonicalCharge432
import ActualOldPhysicalPolynomialBranchCharge432
import ActualOldMarkedBranchAssignedCharge432

/-! Arbitrary actual physical homogeneous label branch, not only
the special equation E1/E2 and follower. The original polyAt
branch and its numbered physical raw slots are retained through
the actual canonical raw sort and the original three-list key.
Its raw coefficient and sort sign are not replaced by phases. -/
noncomputable section
open scoped BigOperators
namespace Step17Source.Occupied.Marked
open LatticeGap LatticeCharacter OrderedIndex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualPathMatrixWickRead851
variable {N M:ℕ+}{Read:Type*}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]

theorem actualOldPolynomialCanonicalRawCharge432(a:ℝ)(U:Config N.val)(x:Site N.val)
    (P:Raw)(q:ZMod 4)(hP:rawQuarter P=actualOldQuarterCharacter432 q•P)
    (b:ActualOldPhysicalPolynomialBranch432 N.val)
    (hb:b∈actualOldPhysicalPolynomialBranches432 a U x P)(hn:b.2.1≠0)
    (c:ℂ)(w:List (OldRawIndex N.val))(hc:actualOldRawCanonical b.2.2=some (c,w)):
    (w.map (fun i=>if actualOldNativeChiralSide432 ((slotOrder N.val).symm i)
      then (1:ZMod 4) else -1)).sum=q:=by
  rw [actualOldRawCanonicalCharge432 _ _ _ hc]
  simpa [actualOldNativeRawCharge432,actualOldNativeChiralSide432] using
    actualOldPhysicalPolynomialBranchCharge432 a U x P q hP b hb hn

theorem actualOldRawPolynomialAssignedCharge432(a:ℝ)(U:Config N.val)(x:Site N.val)
    (P:Raw)(q t:ZMod 4)(hP:rawQuarter P=actualOldQuarterCharacter432 q•P)
    (b:ActualOldPhysicalPolynomialBranch432 N.val)
    (hb:b∈actualOldPhysicalPolynomialBranches432 a U x P)(hn:b.2.1≠0)
    (c:ℂ)(w:List (OldRawIndex N.val))(hc:actualOldRawCanonical b.2.2=some (c,w))
    (A C:List (SignedSlot (Slot N.val)))(hw:w.Nodup)(hA:A.Nodup)(hC:C.Nodup)
    (hPrior:(A.map actualOldSignedCharge432).sum=t)
    (hComp:(C.map actualOldSignedCharge432).sum=0)
    (W:ActualOldResolvedWick432 N M Read)
    (hPlus:∀i j,actualOldNativeChiralSide432 i=false→∀p:W.Pplus.bank.Path i j,W.Pplus.bank.coef i j p=0)
    (hMinus:∀i j,actualOldNativeChiralSide432 i=true→∀p:W.Pminus.bank.Path i j,W.Pminus.bank.coef i j p=0)
    (h:ℝ)(d:ActualPhysicalAssignment (actualOldThreeListKey w A C hw hA hC)
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank):
    actualOldExteriorCharge432 actualOldSignedCharge432 (q+t)
      ((b.2.1*c) • actualPathAssignmentVector (actualOldThreeListKey w A C hw hA hC)
        (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank h d):=by
  apply actualOldExteriorChargeSmul432
  intro out hn'
  rw [actualPathAssignmentVector_coeff] at hn'
  have he:=actualOldNativeSelectedAssignmentCharge432 W hPlus hMinus
    (actualOldThreeListKey w A C hw hA hC) d h out hn'
  rw [actualOldThreeListKeyCharge432,
    actualOldPolynomialCanonicalRawCharge432 a U x P q hP b hb hn c w hc,hPrior,hComp,add_zero] at he
  exact he

end Step17Source.Occupied.Marked
