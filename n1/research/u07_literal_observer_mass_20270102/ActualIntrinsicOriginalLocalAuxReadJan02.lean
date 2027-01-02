import ActualOldReverseCompleteRawRecordConstructor432
import ActualIntrinsicCanonicalMeasuredMasterNativeJan02
import ActualIntrinsicCompleteTraceIntegralJan02

/-! Direct original outer reference operator for the
canonical local event and its same-chart Gaussian. No
independent fitted sample or normalization. Source candidate
pending native coimport; event and value must be the direct
canonical compiler, not arbitrary admitted global branches. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualStationaryCompleteRawRead944 XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {n m:ℕ}{S A B T I J C Aux G X Label Out:Type*}
 [Fintype A][Nonempty A][Fintype B][Nonempty B][Fintype T]
 [Fintype I][Fintype J][Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux]
 [Fintype G][Nonempty G][Fintype X][Fintype Out][LinearOrder Out]
variable (U:S→Config n)(treeW:Site m→T→ℝ)(treeUnit:∀s,∑t:T,treeW s t=1)
variable (x:S)(len:C→ℕ)
local notation "Sample"=>ActualOldReverseWholeRawSample432 m A B T I J
local notation "Dref"=>actualOldReverseFullRawReference432 U treeW treeUnit (I:=I)(J:=J)
local notation "Ext"=>CoeffExt (Out:=Out)

/-- One genuine intrinsic local leaf is tested on the same
complete original reverse reference sample, including the
same repair colour word, marks, site frames and priorities.
The provided event is the canonical local graph test;
physical local integral is the canonical same-chart Used
integral with that exact sample. -/
variable (present:Label→Sample→Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→Prop)
variable (value:∀l s c a g t,present l s c a g t→Ext)

def actualIntrinsicOriginalLocalAuxObserverJan02(l:Label)(o:Finset Out)(s:Sample):
    Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→ℂ:=
  fun c a g t=>
    if h:present l s c a g t then actualOutputCoefficient o (value l s c a g t h) else 0

/-- Exact donor operator, including the genuine correlated
cycle law and shared frame/priority integrals INSIDE the
original uniform tag and frozen Haar reference read.
No factor 1 over the probability of the local event. -/
def actualIntrinsicOriginalLocalAuxCoeffJan02(l:Label)(o:Finset Out):ℂ:=
  Dref.read (fun s=>repairAuxRead len
    (actualIntrinsicOriginalLocalAuxObserverJan02 len present value l o s)) x

/-- Exact zero-safe reduction for a common local reference
sample. Different local events/coordinates must compare on
the actual complete reference data, not by selection of a
nonzero nominal integrand. -/
theorem actualIntrinsicOriginalLocalAuxReplayJan02
    (present':Label→Sample→Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→Prop)
    (value':∀l s c a g t,present' l s c a g t→Ext)(l:Label)(o:Finset Out)
    (hp:∀s c a g t,present l s c a g t↔present' l s c a g t)
    (hv:∀s c a g t h,actualOutputCoefficient o (value l s c a g t h)=
       actualOutputCoefficient o (value' l s c a g t ((hp s c a g t).mp h))):
    actualIntrinsicOriginalLocalAuxCoeffJan02 U treeW treeUnit x len present value l o=
      actualIntrinsicOriginalLocalAuxCoeffJan02 U treeW treeUnit x len present' value' l o:=by
  unfold actualIntrinsicOriginalLocalAuxCoeffJan02
  congr 1
  funext s
  congr 1
  funext c a g t
  unfold actualIntrinsicOriginalLocalAuxObserverJan02
  by_cases h:present l s c a g t
  · rw [dif_pos h,dif_pos ((hp s c a g t).mp h),hv s c a g t h]
  · rw [dif_neg h,dif_neg (fun h'=>h ((hp s c a g t).mpr h'))]

/-- Preferred production interface: one actual canonical
local Option compiler, not independent presence/value
callbacks. The caller MUST use the canonical physical
presence and actual CompleteLocalTraceOption source; this
operator does not establish that its input is that source.
The original auxiliary operator is unchanged. -/
def actualIntrinsicOriginalLocalAuxOptionCoeffJan02
    (compile:Label→Sample→Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→Option Ext)
    (l:Label)(o:Finset Out):ℂ:=
  Dref.read (fun s=>repairAuxRead len (fun c a g t=>
    match compile l s c a g t with
    | none=>0
    | some w=>actualOutputCoefficient o w)) x

theorem actualIntrinsicOriginalLocalAuxOptionReadJan02
    (compile:Label→Sample→Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→Option Ext)
    (l:Label)(o:Finset Out):
    actualIntrinsicOriginalLocalAuxOptionCoeffJan02 U treeW treeUnit x len compile l o=
      Dref.read (fun s=>repairAuxRead len (fun c a g t=>
        match compile l s c a g t with
        | none=>0
        | some w=>actualOutputCoefficient o w)) x:=rfl

end
end Step17Source.Occupied.Marked
