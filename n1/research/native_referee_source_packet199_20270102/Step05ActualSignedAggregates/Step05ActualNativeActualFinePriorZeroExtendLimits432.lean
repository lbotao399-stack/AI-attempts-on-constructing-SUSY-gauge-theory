import Step05ActualNativeFineZeroExtendCauchy432
import Step05ActualNativeActualSignedRootLimits432
import Step05ActualNativePhysicalInputAndPeriodCore432
import Step05ActualNativeJointAllLiftedBasis432
import Step05ActualNativeFinePhysicalPeriodReindex432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology
open Filter
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance finePriorExpN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance finePriorExpM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance finePriorExpDec(n:ℕ):DecidableEq (RawTopNativeJointAllSlot432 (NF n) (MC n)):=Classical.decEq _
local notation "center"=>rawTopNativeP2ExpansionCenterLift432 step
set_option maxHeartbeats 1000000
theorem rawTopNativeActualFineP3ZeroExtendPhysicalCauchy432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector)(q:Fin 3→RawTopNativeLiftedAllSlot432):
    CauchySeq (fun n:ℕ=>rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n))
      (rawTopNativeSignedAverageRootTensor432 (NF n) (rawTopNativeFineP3RootTensor432 steps row) (fun j=>(cut j:ZMod (NF n).val))
        (fun j=>(center j:ZMod (NF n).val))) (h,rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) x)
      (fun j=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q j))):=by
  apply rawTopNativeFineZeroExtendCauchy432 step (fun n=>RawTopOrdinarySignedChannel432×Site (NF n).val)
  intro v
  let F:=fun N:ℕ+=>letI:NeZero N.val:=⟨N.ne_zero⟩
    rawTopNativeSignedAverageRootTensor432 N (rawTopNativeFineP3RootTensor432 steps row) (fun j=>(cut j:ZMod N.val))
      (fun j=>(center j:ZMod N.val)) (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (v j))
  exact rawTopNativeFinePhysicalPeriodReindex432 step F (rawTopNativeActualSignedFineP3FixedRootCauchy432 J steps hA hJ κmin hmin hκ row hRow cut center h x v)
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFineP3ZeroExtendPhysicalCauchy432
theorem rawTopNativeActualFineP4ZeroExtendPhysicalCauchy432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector)(q:Fin 4→RawTopNativeLiftedAllSlot432):
    CauchySeq (fun n:ℕ=>rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n))
      (rawTopNativeSignedAverageRootTensor432 (NF n) (rawTopNativeFineP4RootTensor432 steps row) (fun j=>(cut j:ZMod (NF n).val))
        (fun j=>(center j:ZMod (NF n).val))) (h,rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) x)
      (fun j=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q j))):=by
  apply rawTopNativeFineZeroExtendCauchy432 step (fun n=>RawTopOrdinarySignedChannel432×Site (NF n).val)
  intro v
  let F:=fun N:ℕ+=>letI:NeZero N.val:=⟨N.ne_zero⟩
    rawTopNativeSignedAverageRootTensor432 N (rawTopNativeFineP4RootTensor432 steps row) (fun j=>(cut j:ZMod N.val))
      (fun j=>(center j:ZMod N.val)) (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (v j))
  exact rawTopNativeFinePhysicalPeriodReindex432 step F (rawTopNativeActualSignedFineP4FixedRootCauchy432 J steps hA hJ κmin hmin hκ row hRow cut center h x v)
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFineP4ZeroExtendPhysicalCauchy432
theorem rawTopNativeActualPriorC3LeadingZeroExtendPhysicalCauchy432
    (u:ℝ)(hu:0<u)(old3:RawTopDirectC3Bank432)(hOld3:rawTopActualC3PriorWeighted432 old3 u)
    (cut:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector)(q:Fin 3→RawTopNativeLiftedAllSlot432):
    CauchySeq (fun n:ℕ=>rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n))
      (rawTopNativeSignedAverageRootTensor432 (NF n) (rawTopNativeActualC3PriorLeadingTensor432 (N:=NF n) old3) (fun j=>(cut j:ZMod (NF n).val))
        (fun j=>((0:LiftVector) j:ZMod (NF n).val))) (h,rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) x)
      (fun j=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q j))):=by
  apply rawTopNativeFineZeroExtendCauchy432 step (fun n=>RawTopOrdinarySignedChannel432×Site (NF n).val)
  intro v
  let F:=fun N:ℕ+=>letI:NeZero N.val:=⟨N.ne_zero⟩
    rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC3PriorLeadingTensor432 (N:=N) old3) (fun j=>(cut j:ZMod N.val))
      (fun j=>((0:LiftVector) j:ZMod N.val)) (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (v j))
  exact rawTopNativeFinePhysicalPeriodReindex432 step F (rawTopNativeActualSignedC3PriorLeadingFixedRootCauchy432 u hu old3 hOld3 cut (0:LiftVector) h x v)
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPriorC3LeadingZeroExtendPhysicalCauchy432
theorem rawTopNativeActualPriorC3QuarticZeroExtendPhysicalCauchy432
    (u:ℝ)(hu:0<u)(old3:RawTopDirectC3Bank432)(hOld3:rawTopActualC3PriorWeighted432 old3 u)
    (cut:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector)(q:Fin 4→RawTopNativeLiftedAllSlot432):
    CauchySeq (fun n:ℕ=>rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n))
      (rawTopNativeSignedAverageRootTensor432 (NF n) (rawTopNativeActualC3PriorQuarticTensor432 (N:=NF n) old3) (fun j=>(cut j:ZMod (NF n).val))
        (fun j=>((0:LiftVector) j:ZMod (NF n).val))) (h,rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) x)
      (fun j=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q j))):=by
  apply rawTopNativeFineZeroExtendCauchy432 step (fun n=>RawTopOrdinarySignedChannel432×Site (NF n).val)
  intro v
  let F:=fun N:ℕ+=>letI:NeZero N.val:=⟨N.ne_zero⟩
    rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC3PriorQuarticTensor432 (N:=N) old3) (fun j=>(cut j:ZMod N.val))
      (fun j=>((0:LiftVector) j:ZMod N.val)) (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (v j))
  exact rawTopNativeFinePhysicalPeriodReindex432 step F (rawTopNativeActualSignedC3PriorQuarticFixedRootCauchy432 u hu old3 hOld3 cut (0:LiftVector) h x v)
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPriorC3QuarticZeroExtendPhysicalCauchy432
theorem rawTopNativeActualPriorC4LeadingZeroExtendPhysicalCauchy432
    (u:ℝ)(hu:0<u)(old4:RawTopDirectC4Bank432)(hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (cut:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector)(q:Fin 4→RawTopNativeLiftedAllSlot432):
    CauchySeq (fun n:ℕ=>rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n))
      (rawTopNativeSignedAverageRootTensor432 (NF n) (rawTopNativeActualC4PriorLeadingTensor432 (N:=NF n) old4) (fun j=>(cut j:ZMod (NF n).val))
        (fun j=>((0:LiftVector) j:ZMod (NF n).val))) (h,rawTopNativePeriodizeLiftSite432 (n:=(NF n).val) x)
      (fun j=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q j))):=by
  apply rawTopNativeFineZeroExtendCauchy432 step (fun n=>RawTopOrdinarySignedChannel432×Site (NF n).val)
  intro v
  let F:=fun N:ℕ+=>letI:NeZero N.val:=⟨N.ne_zero⟩
    rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC4PriorLeadingTensor432 (N:=N) old4) (fun j=>(cut j:ZMod N.val))
      (fun j=>((0:LiftVector) j:ZMod N.val)) (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (v j))
  exact rawTopNativeFinePhysicalPeriodReindex432 step F (rawTopNativeActualSignedC4PriorLeadingFixedRootCauchy432 u hu old4 hOld4 cut (0:LiftVector) h x v)
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPriorC4LeadingZeroExtendPhysicalCauchy432
end Step17Source.Occupied.Marked
