import ActualOldCompletedGroupReferenceRead432
import ActualOldFinalOutputFlagPredicateRead432

/-! Original final predicate applied to the actual COMPLETED
one-cs reference coefficient, not the intermediate one-used
Gaussian and not a new component graph. The same physical
fixed output V and complete original output face roster must
be supplied by the actual stage. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualStationaryCompleteRawRead944
  XuGap.ActualStationaryCompleteRepairRead944 XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOutputBadMagnitudeCoverage851
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Out" => SignedSlot (Slot N.val)
variable {C Aux G X : Type*} [Fintype C] [DecidableEq C]
  [Fintype Aux] [DecidableEq Aux] [Fintype G] [Fintype X]
variable {n m : ℕ} {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
variable {I J : Type*} [Fintype I] [Fintype J] {S O : Type*} {y : ℝ}
variable {p : Site m→Prop} {r : Link m→Prop} {q : Site m→Prop}
  [DecidablePred p] [DecidablePred r] [DecidablePred q]
variable (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
      (K:=I⊕J) S O y) (x:S) (len:C→ℕ)
variable (R:Finset Out→RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D x p r q len)

variable {Fi Bo Co Ke:Type}[Fintype Fi][Fintype Bo][Fintype Co][Fintype Ke]
  [DecidableEq Fi][DecidableEq Bo][DecidableEq Co]{nIn:ℕ}[NeZero nIn]
variable (W:Input (n:=nIn)(m:=N.val)(F:=Fi)(B:=Bo)(C:=Co)(K:=Ke))

/-- Current X is the genuine numerical/selection graph support.
The external final flag test is attached after completion and
has no new current raw/Used query. Its actual fixed V and next
predicate read history are registered separately. -/
def actualOldCompletedGroupActualFinalFlag432
    (Y Dflag:Finset (NativeSite N.val))(I0:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(valid:actualOldValidSubsetChain432 I0 cs):
    ActualIntegratedFullActivity (Site:=NativeSite N.val)(ExtLabel:=Mark)(Out:=Out):=
  actualOldFinalOutputFlagGuard432 W
    (actualOldCompletedGroupReferenceActivity432 D x len R Y Dflag I0 cs valid)

theorem actualOldCompletedGroupActualFinalFlag_coeff432
    (Y Dflag:Finset (NativeSite N.val))(I0:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(valid:actualOldValidSubsetChain432 I0 cs)
    (out:Finset Out):
    actualOutputCoefficient out
      (actualOldCompletedGroupActualFinalFlag432 D x len R W Y Dflag I0 cs valid).value=
      if actualOutputBadSites W∩Y=Dflag then (R out).read else 0:=by
  classical
  by_cases h:actualOutputBadSites W∩Y=Dflag
  · simp [actualOldCompletedGroupActualFinalFlag432,actualOldFinalOutputFlagGuard432,
      actualOldCompletedGroupReferenceActivity432,actualOldSelectedIntegratedActivity432,h,
      actualOldCompletedGroupReferenceValue_coeff432]
  · simp [actualOldCompletedGroupActualFinalFlag432,actualOldFinalOutputFlagGuard432,
      actualOldCompletedGroupReferenceActivity432,actualOldSelectedIntegratedActivity432,h]

theorem actualOldCompletedGroupActualFinalFlag_shape432
    (Y Dflag:Finset (NativeSite N.val))(I0:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(valid:actualOldValidSubsetChain432 I0 cs):
    (actualOldCompletedGroupActualFinalFlag432 D x len R W Y Dflag I0 cs valid).X=Y∧
    (actualOldCompletedGroupActualFinalFlag432 D x len R W Y Dflag I0 cs valid).D=Dflag∧
    (actualOldCompletedGroupActualFinalFlag432 D x len R W Y Dflag I0 cs valid).markedInput=
      actualOldMarkedInputGroups432 cs:=by
  exact ⟨rfl,rfl,rfl⟩

end
end Step17Source.Occupied.Marked
