import ActualCompleteRepairTreeLiftSeamSource
import ActualOldLaterSelectedGroupConditionalActivity432

/-! Complete the one actual selected original group after its
literal used Gaussian, on the true outer repair/tree/raw
conditional reference. This is exactly RepairTreeRecord,
with the group coefficient as its complete scalar observer;
no per-output independent law or duplicate gauge density.
The actual selected observer equality is the source receipt. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualStationaryCompleteRawRead944
  XuGap.ActualStationaryCompleteRepairRead944 XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark OutputSite:Type}[Fintype Mark][LinearOrder Mark][DecidableEq OutputSite]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Out" => SignedSlot (Slot N.val)
variable {C Aux G X : Type*} [Fintype C] [DecidableEq C]
  [Fintype Aux] [DecidableEq Aux] [Fintype G] [Fintype X]
variable {n m : ℕ} {A B T : Type} [Fintype A] [Fintype B] [Fintype T]
  {I J : Type*} [Fintype I] [Fintype J] {S O : Type*} {y : ℝ}
variable {p : Site m→Prop} {r : Link m→Prop} {q : Site m→Prop}
  [DecidablePred p] [DecidablePred r] [DecidablePred q]
variable (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
      (K:=I⊕J) S O y) (x:S) (len:C→ℕ)

/-- One complete ORIGINAL outer coefficient observer per
physical output label, all on the SAME D, state and complete
declared query sets. The local observer is the actual group
raw output from its one used Gaussian; the exact relation
is a physical registration premise, not manufactured by
choosing independently normalized observations. -/
variable (R:Finset Out→RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X) D x p r q len)

def actualOldCompletedGroupReferenceValue432 (I0:Finset Mark):OldInheritedExt432 N.val:=
  actualOldEmittedExterior432 (fun I' out=>if I'=I0 then (R out).read else 0) I0

theorem actualOldCompletedGroupReferenceValue_coeff432
    (I0:Finset Mark)(out:Finset Out):
    actualOutputCoefficient out (actualOldCompletedGroupReferenceValue432 D x len R I0)=
      (R out).read:=by
  unfold actualOldCompletedGroupReferenceValue432
  rw [actualOldEmittedExterior_coeff432]
  simp

/-- The conditional group read is not mislabeled as completed.
Only this actual full outer source gives the final connected
activity. Keep the true nonempty input groups until the
original connected nonlinear/scalar/restore decision. -/
def actualOldCompletedGroupReferenceActivity432
    (Y Dflag:Finset OutputSite)(I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (valid:actualOldValidSubsetChain432 I0 cs):
    ActualIntegratedFullActivity (Site:=OutputSite)(ExtLabel:=Mark)(Out:=Out):=
  actualOldSelectedIntegratedActivity432 Y Dflag I0 cs valid
    (actualOldCompletedGroupReferenceValue432 D x len R I0)

theorem actualOldCompletedGroupReferenceActivity_coeff432
    (Y Dflag:Finset OutputSite)(I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (valid:actualOldValidSubsetChain432 I0 cs)(out:Finset Out):
    actualOutputCoefficient out
      (actualOldCompletedGroupReferenceActivity432 D x len R Y Dflag I0 cs valid).value=
      (R out).read:=
  actualOldCompletedGroupReferenceValue_coeff432 D x len R I0 out

/-- Literal original local conditional reference read, not
product of separately averaged numerical path factors.
Each repairAuxRead receives the COMPLETE group observer. -/
theorem actualOldCompletedGroupReference_local432
    (hy:0≤y)(I0:Finset Mark)(out:Finset Out):
    actualOutputCoefficient out (actualOldCompletedGroupReferenceValue432 D x len R I0)=
      ∑ i:({z:Site m//p z}→A),∑ j:({e:Link m//r e}→B),
      ∑ k:({z:Site m//q z}→T),
      (∫ V:I→SU2,repairAuxRead len ((R out).localF i j k V)*
        (originalRawRosterDensity944 y ((R out).qLocal i j k) V:ℂ)
        ∂(Measure.pi fun _ :I=>gaugeHaar))*
      (∏ z:{z:Site m//p z},(D.s x (D.U x) z (i z):ℂ))*
      (∏ e:{e:Link m//r e},((R out).bLocal i e (j e):ℂ))*
      (∏ z:{z:Site m//q z},((R out).treeW z (k z):ℂ)):=by
  rw [actualOldCompletedGroupReferenceValue_coeff432]
  exact (R out).read_eq_local hy

/-- Exact binding of the complete local observer to the true
group conditional source on the same held tag/raw/repair
arguments. The actual group callback carries the complete used
integral and physical source factor, not one scalar per path. -/
theorem actualOldCompletedGroupReference_groupSource432
    (hy:0≤y)(I0:Finset Mark)(out:Finset Out)
    (inner:({z:Site m//p z}→A)→({e:Link m//r e}→B)→
      ({z:Site m//q z}→T)→(I→SU2)→Finset Out→
        AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)
    (hRead:∀ i j k V,(R out).localF i j k V=inner i j k V out):
    actualOutputCoefficient out (actualOldCompletedGroupReferenceValue432 D x len R I0)=
      ∑ i:({z:Site m//p z}→A),∑ j:({e:Link m//r e}→B),
      ∑ k:({z:Site m//q z}→T),
      (∫ V:I→SU2,repairAuxRead len (inner i j k V out)*
        (originalRawRosterDensity944 y ((R out).qLocal i j k) V:ℂ)
        ∂(Measure.pi fun _ :I=>gaugeHaar))*
      (∏ z:{z:Site m//p z},(D.s x (D.U x) z (i z):ℂ))*
      (∏ e:{e:Link m//r e},((R out).bLocal i e (j e):ℂ))*
      (∏ z:{z:Site m//q z},((R out).treeW z (k z):ℂ)):=by
  rw [actualOldCompletedGroupReference_local432 D x len R hy I0 out]
  simp_rw [hRead]

end
end Step17Source.Occupied.Marked
