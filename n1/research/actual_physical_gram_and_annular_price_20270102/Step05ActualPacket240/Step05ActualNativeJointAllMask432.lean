import Step05ActualNativeJointAllBasis432

/-! Exact physical joint slot projection onto a finite read roster.
The true fine/frame/coarse packing fixes all kept coordinates and
annihilates a basis outside the roster. No independent fitted state. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable (N M:ℕ+)
local instance :NeZero N.val:=⟨N.ne_zero⟩
local instance :NeZero M.val:=⟨M.ne_zero⟩
local notation "S"=>RawTopNativeJointAllSlot432 N M
local notation "X"=>RawTopActualJointAllInput432 N M
local instance :DecidableEq S:=Classical.decEq _

def rawTopNativeJointAllMask432(R:Finset S):X→L[ℝ]X:=
  (rawTopNativeJointAllPackCLM432 N M).comp ((LinearMap.toContinuousLinearMap {
    toFun:=fun q:S→ℝ=>fun j=>if j∈R then q j else 0
    map_add':=by intro q r;funext j;by_cases h:j∈R <;> simp [h]
    map_smul':=by intro a q;funext j;by_cases h:j∈R <;>simp [h] }).comp
      (rawTopNativeJointAllReadCLM432 N M))

theorem rawTopNativeJointAllMaskRead432(R:Finset S)(p:X)(j:S):
    rawTopNativeJointAllRead432 N M (rawTopNativeJointAllMask432 N M R p) j=
      if j∈R then rawTopNativeJointAllRead432 N M p j else 0:=by
  change rawTopNativeJointAllRead432 N M (rawTopNativeJointAllPack432 N M (fun j=>
    if j∈R then rawTopNativeJointAllRead432 N M p j else 0)) j=_
  rw [rawTopNativeJointAllReadPack432]

theorem rawTopNativeJointAllMaskAbsent432(R:Finset S)(j:S)(hj:j∉R):
    rawTopNativeJointAllMask432 N M R (rawTopNativeJointAllBasis432 N M j)=0:=by
  have h:rawTopNativeJointAllRead432 N M (rawTopNativeJointAllMask432 N M R (rawTopNativeJointAllBasis432 N M j))=0:=by
    funext i
    rw [rawTopNativeJointAllMaskRead432]
    change (if i∈R then rawTopNativeJointAllRead432 N M (rawTopNativeJointAllPack432 N M (Pi.single j 1)) i else 0)=0
    rw [rawTopNativeJointAllReadPack432]
    by_cases hi:i∈R
    · have hne:i≠j:=fun h=>hj (h▸hi)
      simp [hi,Pi.single_apply,hne]
    · simp [hi]
  have he:=congrArg (rawTopNativeJointAllPack432 N M) h
  rw [rawTopNativeJointAllPackRead432] at he
  exact he
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllMaskRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllMaskAbsent432
