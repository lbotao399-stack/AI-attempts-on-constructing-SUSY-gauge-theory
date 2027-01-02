import Step05ActualNativeOriginalSignedA0RootAggregate432
import Step05ActualNativeFineP3P4CompleteRootPin432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology Matrix Matrix.Norms.L2Operator
open Filter
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeDirectA0N432 step n
local notation "MC" n=>rawTopNativeDirectA0M432 n
local instance concreteA0N(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance concreteA0M(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance concreteA0Metric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
local instance concreteA0Dec(n:ℕ):DecidableEq (RawTopNativeJointAllSlot432 (NF n) (MC n)):=Classical.decEq _
local notation "D" n=>rawTopNativeDirectStoredStrikeCell432 n

def rawTopNativeSignedA0PhysicalAggregate432(k:ℕ)(steps:List ActualOrdinaryHistoryStep)(cut center:LiftVector)
    (T:∀N:ℕ+,Site N.val→(Fin k→RawTopNativePhysicalJetSlot432 N.val)→ℝ)
    (y:Fin k→LiftVector)(q:Fin k→Fin 4×Fin 3)(n:ℕ):ℝ:=
      ∑r:RawTopOrdinarySignedChannel432×Site (NF n).val,
      rawTopNativeTensorSubst432
        (rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 (NF n) (MC n))
          (rawTopNativeSignedAverageRootTensor432 (NF n) (T (NF n)) (fun j=>(cut j:ZMod (NF n).val))
            (fun j=>(center j:ZMod (NF n).val))))
        (rawTopNativeActualA0AllStrikeMatrix432 (N:=NF n) (M:=MC n) steps step) r
        (fun t=>(D n).symm (fun j=>(y t j:ZMod (MC n).val),q t))
set_option maxHeartbeats 4000000

theorem rawTopNativeActualFineP3A0AggregateCauchy432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut:LiftVector)(y:Fin 3→LiftVector)(q:Fin 3→Fin 4×Fin 3):
    CauchySeq (rawTopNativeSignedA0PhysicalAggregate432 step 3 steps cut (rawTopNativeP2ExpansionCenterLift432 step)
      (fun N=>letI:NeZero N.val:=⟨N.ne_zero⟩;rawTopNativeFineP3RootTensor432 steps row) y q):=by
  let η:=actualOldHistUniformContourWidth432 J κmin row/4
  have hη:0<η:=div_pos (actualOldDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0).1 (by norm_num)
  let C:=rawTopNativeFineRowRootPinConst432 J κmin row
  let B:ℝ:=((Fintype.card HistTwo:ℝ)*3*(|row.cdfine| *(C*C)+C*C))
  have hC:1≤C:=rawTopNativeFineRowRootPinConstOne432 J κmin row
  have hB:0≤B:=by unfold B;positivity
  exact rawTopNativeOriginalSignedA0RootAggregate432 step J steps hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs 3 0 cut
    (rawTopNativeP2ExpansionCenterLift432 step)
    (fun N=>letI:NeZero N.val:=⟨N.ne_zero⟩;rawTopNativeFineP3RootTensor432 steps row)
    (η/16) B (by positivity) hB
    (fun N=>rawTopNativeFineP3CompleteRootPin432 N J steps hA hJ κmin hmin hκ row hRow)
    (rawTopNativeFineP3RootPhysicalCauchy432 J steps hA hJ κmin hmin hκ row hRow) y q

theorem rawTopNativeActualFineP4A0AggregateCauchy432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut:LiftVector)(y:Fin 4→LiftVector)(q:Fin 4→Fin 4×Fin 3):
    CauchySeq (rawTopNativeSignedA0PhysicalAggregate432 step 4 steps cut (rawTopNativeP2ExpansionCenterLift432 step)
      (fun N=>letI:NeZero N.val:=⟨N.ne_zero⟩;rawTopNativeFineP4RootTensor432 steps row) y q):=by
  let η:=actualOldHistUniformContourWidth432 J κmin row/4
  have hη:0<η:=div_pos (actualOldDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0).1 (by norm_num)
  let C:=rawTopNativeFineRowRootPinConst432 J κmin row
  let B:ℝ:=((Fintype.card HistTwo:ℝ)*3*(|row.cdfine| *(C*C+|(1/2:ℝ)| *(C*C))+(C*C)+|(1/2:ℝ)| *(C*C))+|row.cdfine/8| *((Fintype.card HistTwo:ℝ)*3*3*((C*C)*(C*C))))
  have hC:1≤C:=rawTopNativeFineRowRootPinConstOne432 J κmin row
  have hB:0≤B:=by unfold B;positivity
  exact rawTopNativeOriginalSignedA0RootAggregate432 step J steps hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs 4 0 cut
    (rawTopNativeP2ExpansionCenterLift432 step)
    (fun N=>letI:NeZero N.val:=⟨N.ne_zero⟩;rawTopNativeFineP4RootTensor432 steps row)
    (η/16) B (by positivity) hB
    (fun N=>rawTopNativeFineP4CompleteRootPin432 N J steps hA hJ κmin hmin hκ row hRow)
    (rawTopNativeFineP4RootPhysicalCauchy432 J steps hA hJ κmin hmin hκ row hRow) y q

theorem rawTopNativeActualPriorC3LeadingA0AggregateCauchy432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)(hBank:rawTopActualC3PriorWeighted432 bank η)
    (cut:LiftVector)(y:Fin 3→LiftVector)(q:Fin 3→Fin 4×Fin 3):
    CauchySeq (rawTopNativeSignedA0PhysicalAggregate432 step 3 steps cut 0
      (fun N=>letI:NeZero N.val:=⟨N.ne_zero⟩;rawTopNativeActualC3PriorLeadingTensor432 (N:=N) bank) y q):=by
  let σ:=rawTopNativeJetAbsorbRate432 η 1
  have hσ:0<σ:=by unfold σ rawTopNativeJetAbsorbRate432;positivity
  let B:ℝ:=(rawTopNativePriorLeadingUniformLeafCap432 η)^3*
      (∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),|bank a.2 a.1.1 a.1.2| *Real.exp (η*(rawTopActualC3RouteLength432 a.2:ℝ)))
  have hCap:0≤rawTopNativePriorLeadingUniformLeafCap432 η:=rawTopNativePriorLeadingUniformLeafCapNonneg432 η hη
  have hB:0≤B:=by unfold B;positivity
  apply rawTopNativeOriginalSignedA0RootAggregate432 step J steps hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs 3 0 cut 0
    (fun N=>letI:NeZero N.val:=⟨N.ne_zero⟩;rawTopNativeActualC3PriorLeadingTensor432 (N:=N) bank)
    σ B hσ hB _ (rawTopNativeC3PriorLeadingFixedRootCauchy432 η hη bank hBank) y q
  intro N
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
  have h:=rawTopNativeActualC3PriorLeadingTensorMass432 (N:=N) (M:=N) 1 (by simp) η hη bank hBank
  refine ⟨hB,?_,?_⟩
  · intro r
    simpa only [σ,B,rawTopNativeTensorRootWeight432,rawTopNativePriorTensorWeight432,mul_comm] using h.1 r
  · intro s q0
    simpa only [σ,B,rawTopNativePinnedTensorMass432,rawTopNativeTensorRootWeight432,rawTopNativePriorTensorWeight432,mul_comm] using h.2 s q0

theorem rawTopNativeActualPriorC3QuarticA0AggregateCauchy432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)(hBank:rawTopActualC3PriorWeighted432 bank η)
    (cut:LiftVector)(y:Fin 4→LiftVector)(q:Fin 4→Fin 4×Fin 3):
    CauchySeq (rawTopNativeSignedA0PhysicalAggregate432 step 4 steps cut 0
      (fun N=>letI:NeZero N.val:=⟨N.ne_zero⟩;rawTopNativeActualC3PriorQuarticTensor432 (N:=N) bank) y q):=by
  let σ:=rawTopNativeJetAbsorbRate432 η 2
  have hσ:0<σ:=by unfold σ rawTopNativeJetAbsorbRate432;positivity
  let B:ℝ:=3*(rawTopNativePriorQuarticUniformLeafCap432 η)^3*
      (∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),|bank a.2 a.1.1 a.1.2| *Real.exp (η*(rawTopActualC3RouteLength432 a.2:ℝ)))
  have hCap:0≤rawTopNativePriorQuarticUniformLeafCap432 η:=by unfold rawTopNativePriorQuarticUniformLeafCap432 rawTopNativeJetTensorCap432 rawTopNativeJetPolyCap432 rawTopNativePhysicalJetColorCap432;positivity
  have hB:0≤B:=by unfold B;positivity
  apply rawTopNativeOriginalSignedA0RootAggregate432 step J steps hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs 4 0 cut 0
    (fun N=>letI:NeZero N.val:=⟨N.ne_zero⟩;rawTopNativeActualC3PriorQuarticTensor432 (N:=N) bank)
    σ B hσ hB _ (rawTopNativeC3PriorQuarticFixedRootCauchy432 η hη bank hBank) y q
  intro N
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
  have h:=rawTopNativeActualC3PriorQuarticTensorMass432 (N:=N) (M:=N) 1 (by simp) η hη bank hBank
  refine ⟨hB,?_,?_⟩
  · intro r
    simpa only [σ,B,rawTopNativeTensorRootWeight432,rawTopNativePriorTensorWeight432,mul_comm] using h.1 r
  · intro s q0
    simpa only [σ,B,rawTopNativePinnedTensorMass432,rawTopNativeTensorRootWeight432,rawTopNativePriorTensorWeight432,mul_comm] using h.2 s q0

theorem rawTopNativeActualPriorC4LeadingA0AggregateCauchy432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (η:ℝ)(hη:0<η)(bank:RawTopDirectC4Bank432)(hBank:rawTopActualC4PriorWeighted432 bank η)
    (cut:LiftVector)(y:Fin 4→LiftVector)(q:Fin 4→Fin 4×Fin 3):
    CauchySeq (rawTopNativeSignedA0PhysicalAggregate432 step 4 steps cut 0
      (fun N=>letI:NeZero N.val:=⟨N.ne_zero⟩;rawTopNativeActualC4PriorLeadingTensor432 (N:=N) bank) y q):=by
  let σ:=rawTopNativeJetAbsorbRate432 η 1
  have hσ:0<σ:=by unfold σ rawTopNativeJetAbsorbRate432;positivity
  let B:ℝ:=(rawTopNativePriorLeadingUniformLeafCap432 η)^4*
      (∑'a:RawTopActualC4Label432×(Fin 3→LiftVector),|bank a.2 a.1.1 a.1.2| *Real.exp (η*(rawTopActualC4RouteLength432 a.2:ℝ)))
  have hCap:0≤rawTopNativePriorLeadingUniformLeafCap432 η:=rawTopNativePriorLeadingUniformLeafCapNonneg432 η hη
  have hB:0≤B:=by unfold B;positivity
  apply rawTopNativeOriginalSignedA0RootAggregate432 step J steps hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs 4 0 cut 0
    (fun N=>letI:NeZero N.val:=⟨N.ne_zero⟩;rawTopNativeActualC4PriorLeadingTensor432 (N:=N) bank)
    σ B hσ hB _ (rawTopNativeC4PriorLeadingFixedRootCauchy432 η hη bank hBank) y q
  intro N
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
  have h:=rawTopNativeActualC4PriorLeadingTensorMass432 (N:=N) (M:=N) 1 (by simp) η hη bank hBank
  refine ⟨hB,?_,?_⟩
  · intro r
    simpa only [σ,B,rawTopNativeTensorRootWeight432,rawTopNativePriorTensorWeight432,mul_comm] using h.1 r
  · intro s q0
    simpa only [σ,B,rawTopNativePinnedTensorMass432,rawTopNativeTensorRootWeight432,rawTopNativePriorTensorWeight432,mul_comm] using h.2 s q0

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFineP3A0AggregateCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFineP4A0AggregateCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPriorC3LeadingA0AggregateCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPriorC3QuarticA0AggregateCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPriorC4LeadingA0AggregateCauchy432
