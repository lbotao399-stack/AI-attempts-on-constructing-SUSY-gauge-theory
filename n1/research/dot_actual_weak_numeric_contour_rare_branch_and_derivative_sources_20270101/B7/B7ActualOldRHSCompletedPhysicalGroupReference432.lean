import B7ActualOldRHSLocalFFromCompleteRaw432
import B7ActualOldRHSPhysicalOuterFrozenReindex432
import ActualOldReverseCompleteRawRecordConstructor432
import ActualOldReverseUniformCompletedGroupFinalWeightedBound432

/-! Actual original reverse outer completed Γ per true selected
cs from its complete direct RHS signed raw source. Derive
retained localF by exact physical query completion; do not
supply a separately fitted local observer. Same uniform tag
reference, one original auxiliary ξ sample on each grid and
frozen Haar. Genuine complete Raw source and its exact
read/pointwise/measurability proofs remain typed receipts.
Outer completion precedes every second-log product.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap
open XuGap.ActualRepairInstructionOrbit851
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualStationaryCompleteRawRead944 XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOutputBadMagnitudeCoverage851
  XuGap.ActualGeneratedSeedGeometry851
open MeasureTheory
open scoped BigOperators
noncomputable section

variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Out" => SignedSlot (Slot N.val)
variable {n m:ℕ}[NeZero n][NeZero m]{S:Type*}{A B T I J:Type*}
  [Fintype A][Nonempty A][Fintype B][Nonempty B]
  [Fintype T][Nonempty T][Fintype I][Fintype J]
variable (rF rC:ℕ)
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local notation "Len"=>actualOldRHSCycleLenPair432 n m rF rC
local notation "Aux"=>ActualOldRHSAuxPair432 n m
local notation "X"=>ActualOldRHSFramePair432 n m
local notation "G"=>PhysicalSignedTagGroup
local notation "Whole"=>ActualOldReverseWholeRawSample432 m A B T I J
local notation "Observer"=>AuxObserver (Aux:=Aux)(G:=G)(X:=X) Len
variable {p:Site m→Prop}{r:Link m→Prop}{q:Site m→Prop}
  [DecidablePred p][DecidablePred r][DecidablePred q]
variable {Fi Bo Co Ke:Type}[Fintype Fi][Fintype Bo][Fintype Co][Fintype Ke]
  [DecidableEq Fi][DecidableEq Bo][DecidableEq Co]{nIn:ℕ}[NeZero nIn]

variable (U:S→Config n)(treeW:Site m→T→ℝ)
variable (treeUnit:∀s,∑t:T,treeW s t=1)(x:S)
local notation "Dref" =>
  actualOldReverseFullRawReference432 U treeW treeUnit (I:=I)(J:=J)

variable (raw:Finset Out→Whole→Observer)
variable (hRead:∀out ω ω',ActualOldRHSOuterRetainedAgreement432 (p:=p)(r:=r)(q:=q) ω ω'→
  raw out ω=raw out ω')
local notation "localF"=>actualOldRHSLocalFfromCompleteRaw432 rF rC (p:=p)(r:=r)(q:=q) raw
variable (hF:∀out ω,AuxIntegrable Len (raw out ω))
variable (hMeas:∀out tag,Measurable (fun UF:(I⊕J)→SU2=>repairAuxRead Len (raw out (tag,UF))))
local notation "IntF"=>actualOldRHSLocalFfromCompleteRawAuxInt432 rF rC (p:=p)(r:=r)(q:=q) raw hF
local notation "MeasF"=>actualOldRHSLocalFfromCompleteRawMeasurable432 rF rC (p:=p)(r:=r)(q:=q) raw hMeas

theorem actualOldRHSCompletedPhysicalLocalFLift432(out:Finset Out)(ω:Whole):
    actualOldReverseLocalObserverLift432 Len (localF out) ω=raw out ω:=
  actualOldRHSLocalF_lift_eq_completeRaw432 rF rC (p:=p)(r:=r)(q:=q) raw hRead out ω


/-- Each actual per-cs positive bound is on the same
full numerical selected Raw. Local observer bounds are
obtained by applying it at its canonical unused completion. -/
variable (hl:∀c,cycleTotal (Len c)≠0)
variable (h R0:ℝ)(hh:0<h)(hR0:0≤R0)
variable (price:Finset Out→ℝ)(hPrice:∀out,0≤price out)
variable (hB:∀out ω c a g t,‖raw out ω c a g t‖≤price out*R0/h^out.card)
local notation "hLocalB"=>fun out i j k V c a g t=>hB out
  (actualOldRHSOuterRetainedCompletion432 (p:=p)(r:=r)(q:=q) i j k V) c a g t

def actualOldRHSCompletedPhysicalGroupRecord432:
    Finset Out→RepairTreeRecord (Aux:=Aux)(G:=G)(X:=X) Dref x p r q Len:=
  actualOldReversePopulatedGroupRecord432 U treeW treeUnit x Len localF hl h R0 hh hR0
    price hPrice IntF MeasF hLocalB

/-- On the literal complete original outer sample, the
constructed record observer equals the same earlier Raw.
No likelihood, density normalizer, or selector added. -/
theorem actualOldRHSCompletedPhysicalGroupRecord_observer432(out:Finset Out)(ω:Whole):
    (actualOldRHSCompletedPhysicalGroupRecord432 rF rC U treeW treeUnit x raw hF hMeas
      hl h R0 hh hR0 price hPrice hB out).F ω=raw out ω:=
  actualOldRHSCompletedPhysicalLocalFLift432 rF rC raw hRead out ω

theorem actualOldRHSCompletedPhysicalGroupFinalWeighted432
    (treePositive:∀s t,0≤treeW s t)
    (W:Input (n:=nIn)(m:=N.val)(F:=Fi)(B:=Bo)(C:=Co)(K:=Ke))
    (Y Dflag:Finset (NativeSite N.val))(I0:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(valid:actualOldValidSubsetChain432 I0 cs)
    (ρnext:ℝ)(hρ:0≤ρnext)(hCarry:ρnext≤h):
    let R:=actualOldRHSCompletedPhysicalGroupRecord432 rF rC U treeW treeUnit x raw hF hMeas
      hl h R0 hh hR0 price hPrice hB
    (∑out:Finset Out,ρnext^out.card*‖actualOutputCoefficient out
      (actualOldCompletedGroupActualFinalFlag432 Dref x Len R W Y Dflag I0 cs valid).value‖)≤
      (∑out:Finset Out,price out)*R0:=
  actualOldReversePopulatedGroupFinalWeighted432 U treeW treeUnit x Len localF
    treePositive hl W Y Dflag I0 cs valid h ρnext R0 hh hρ hCarry hR0
    price hPrice IntF MeasF hLocalB

end
end Step17Source.Occupied.Marked
