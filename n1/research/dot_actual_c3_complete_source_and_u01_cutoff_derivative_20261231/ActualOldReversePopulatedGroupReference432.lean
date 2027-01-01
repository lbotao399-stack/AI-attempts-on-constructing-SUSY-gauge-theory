import ActualOldReverseCompleteRawRecordConstructor432
import ActualOldReverseUniformCompletedGroupFinalWeightedBound432

/-! Direct reverse one-cs reference POPULATION from the
actual complete local one-used source. Construct the same
complete uniform tag/frozen Haar D and each actual retained
record, with raw integrability from genuine measurable
bounded local repair aggregate. No free R/hRead or raw
const1 premise. Actual local numerical Used/owner callback
and its complete genuine physical read registration remain.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap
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
variable {n m:ℕ}{S:Type*}{A B T I J:Type*}
  [Fintype A][Nonempty A][Fintype B][Nonempty B]
  [Fintype T][Fintype I][Fintype J]
variable {C Aux G X:Type*}[Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux]
  [Fintype G][Nonempty G][Fintype X]
variable {p:Site m→Prop}{r:Link m→Prop}{q:Site m→Prop}
  [DecidablePred p][DecidablePred r][DecidablePred q]
variable {Fi Bo Co Ke:Type}[Fintype Fi][Fintype Bo][Fintype Co][Fintype Ke]
  [DecidableEq Fi][DecidableEq Bo][DecidableEq Co]{nIn:ℕ}[NeZero nIn]

variable (U:S→Config n)(treeW:Site m→T→ℝ)
variable (treeUnit:∀s,∑t:T,treeW s t=1)(x:S)(len:C→ℕ)
local notation "Dref" =>
  actualOldReverseFullRawReference432 U treeW treeUnit (I:=I)(J:=J)

variable (localF:Finset Out→({s:Site m//p s}→A)→({e:Link m//r e}→B)→
  ({s:Site m//q s}→T)→(I→SU2)→AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)

/-- Exact same actual declared query sets and group callback
for every output. This constructs record fields; it does
not allow a separately chosen observation/normalization.
Bound and measurability are those of actual one Used
conditional group after original required B including ℓ. -/
def actualOldReversePopulatedGroupRecord432
    (hl:∀c,cycleTotal (len c)≠0)
    (h ρ0:ℝ)(hh:0<h)(hρ0:0≤ρ0)
    (price:Finset Out→ℝ)(hPrice:∀out,0≤price out)
    (hF:∀out i j k V,AuxIntegrable len (localF out i j k V))
    (hMeas:∀out i j k,Measurable (fun V:I→SU2=>repairAuxRead len (localF out i j k V)))
    (hB:∀out i j k V c a g t,‖localF out i j k V c a g t‖≤price out*ρ0/h^out.card):
    Finset Out→RepairTreeRecord (Aux:=Aux)(G:=G)(X:=X) Dref x p r q len:=
  fun out=>
    actualOldReverseCompleteLocalRecord432 U treeW treeUnit x len (localF out)
      (fun tag=>actualOldReverseCompleteLocalObserverIntegrable432 len hl (localF out)
        (hF out) (hMeas out) (price out*ρ0/h^out.card)
        (div_nonneg (mul_nonneg (hPrice out) hρ0) (pow_nonneg hh.le _))
        (hB out) tag)

/-- Actual final group weighted mass at next true radius,
constructed reverse uniform reference and one complete
retained used callback per output. Same actual group cs
and same original physical final fixed guard. No new
likelihood ratio outside localF, no actual forward density. -/
theorem actualOldReversePopulatedGroupFinalWeighted432
    (treePositive:∀s t,0≤treeW s t)
    (hl:∀c,cycleTotal (len c)≠0)
    (W:Input (n:=nIn)(m:=N.val)(F:=Fi)(B:=Bo)(C:=Co)(K:=Ke))
    (Y Dflag:Finset (NativeSite N.val))(I0:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(valid:actualOldValidSubsetChain432 I0 cs)
    (h ρnext R0:ℝ)(hh:0<h)(hρ:0≤ρnext)(hCarry:ρnext≤h)(hR0:0≤R0)
    (price:Finset Out→ℝ)(hPrice:∀out,0≤price out)
    (hF:∀out i j k V,AuxIntegrable len (localF out i j k V))
    (hMeas:∀out i j k,Measurable (fun V:I→SU2=>repairAuxRead len (localF out i j k V)))
    (hB:∀out i j k V c a g t,‖localF out i j k V c a g t‖≤price out*R0/h^out.card):
    let R:=actualOldReversePopulatedGroupRecord432 U treeW treeUnit x len localF
      hl h R0 hh hR0 price hPrice hF hMeas hB
    (∑out:Finset Out,ρnext^out.card*‖actualOutputCoefficient out
      (actualOldCompletedGroupActualFinalFlag432 Dref x len R W Y Dflag I0 cs valid).value‖)≤
      (∑out:Finset Out,price out)*R0:=by
  intro R
  exact actualOldReverseUniformGroupFinalWeightedBound432 U treeW treeUnit treePositive
    (fun _ tag V=>(tag,V))
    (fun F=>∀tag,Integrable (fun V:(I⊕J)→SU2=>F (tag,V))
      (Measure.pi fun _ :(I⊕J)=>gaugeHaar))
    (fun _ F hAdm tag=>hAdm tag) x len hl R W Y Dflag I0 cs valid
    h ρnext R0 hh hρ hCarry hR0 price hPrice hF hB

end
end Step17Source.Occupied.Marked
