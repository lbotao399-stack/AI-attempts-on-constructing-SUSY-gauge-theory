import Step05ActualNativeActualRootedTensorFamily432
import Step05ActualNativeActualFinePriorZeroExtendLimits432
import Step05ActualNativeActualNoiseTensorPoint432
import Step05ActualNativeJointAllNumberedRead432
import Step05ActualNativeNoisePairDescriptorBound432
import Step05ActualNativeActualNoiseBondSupport432
import Step05ActualNativeActualNoiseTensorSemantic432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameCompletedProjector851 XuGap.ActualFrameRowMinimizer851 XuGap.ActualPredictorTrueMean851
open scoped BigOperators ContDiff Topology Matrix.Norms.L2Operator
open Filter
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance rootActualLimitN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance rootActualLimitM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance rootActualLimitDraw:Nonempty (Fin 4 → Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
local notation "G[" n "]"=>rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)
variable (a:∀n:ℕ,Site (MC n).val → TagA)(b:∀n:ℕ,Link (MC n).val → TagB)(hδQ:δQ≤1)
local notation "F[" n "," x "," j "]"=>rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseExpansionFactors432 step D δF δQ Cn rad a b hδQ n x j
local notation "Dsample"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Ssample"=>Dsample→(Fin 3→ℝ)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)(old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)
local notation "center"=>rawTopNativeP2ExpansionCenterLift432 step
private theorem rawTopNativeActualRootCenterCast432(n:ℕ):
    (fun j:Fin 4=>(center j:ZMod (NF n).val))=(fun _:Fin 4=>(((step.L-1)/2:ℕ):ZMod (NF n).val)):=by
  funext j
  have hdiv:(((step.L-1:ℕ):ℤ)/2:ℤ)=(((step.L-1)/2:ℕ):ℤ):=(Int.natCast_ediv _ _).symm
  change ((((step.L-1:ℕ):ℤ)/2:ℤ):ZMod (NF n).val)=_
  simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ZMod (NF n).val)) hdiv
private theorem rawTopNativeActualRootZeroCast432(n:ℕ):
    (fun j:Fin 4=>((0:LiftVector) j:ZMod (NF n).val))=(0:RawTopOrdinaryCoordinate432 (NF n)):=by
  funext j
  simp
theorem rawTopNativeActualCubicRootExpansionCauchy432
    (lift:I→LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K:ℕ)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (ψ:ActualOldBasedMatrixBank432 I→FrameVec I)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (φ:Ssample→(Fin 3→ℝ))(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)
    (hUnique:∀ᶠ v in 𝓝 (0:Ssample),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (P:ℕ)(hP:∀i t,|lift i t|≤(P:ℤ))
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκ:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (u:ℝ)(hu:0<u)(hOld3:rawTopActualC3PriorWeighted432 old3 u)
    (r:RawTopNativeCubicLiftedRoot432)(q:Fin 3→RawTopNativeLiftedAllSlot432):
    CauchySeq (fun n:ℕ=>rawTopNativeActualCubicRootExpansion432 step D δF δQ Cn rad a b hδQ steps row cut old3 n
      (rawTopNativeCubicRootPeriodize432 step n r) (fun i=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q i))):=by
  cases r with
  | inl rr=>
    cases rr with
    | inl rr=>
      rcases rr with ⟨h,x⟩
      have hh:=rawTopNativeActualFineP3ZeroExtendPhysicalCauchy432 step J steps hA hJ κmin hmin hκ row hRow cut h x q
      simp_rw [rawTopNativeActualRootCenterCast432 step] at hh
      exact hh
    | inr rr=>
      rcases rr with ⟨h,x⟩
      have hh:=rawTopNativeActualPriorC3LeadingZeroExtendPhysicalCauchy432 step u hu old3 hOld3 cut h x q
      simp_rw [rawTopNativeActualRootZeroCast432 step] at hh
      exact hh
  | inr rr=>
    rcases rr with ⟨x,j⟩
    have hh:=rawTopNativeActualNoiseOrderedTensorCanonicalCauchy432 step D δF δQ Cn rad a b hδQ 3 q x j lift hLift hInj hδ hsmall hQpos K hCert
      ψ h0 hψ hUniq φ hφ0 hφ hUnique P hP
    exact rawTopNativeRealCauchyMul432 _ _ (rawTopNativeRealCauchyConst432 (step.κ/2)) hh
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualCubicRootExpansionCauchy432
theorem rawTopNativeActualQuarticRootExpansionCauchy432
    (lift:I→LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K:ℕ)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (ψ:ActualOldBasedMatrixBank432 I→FrameVec I)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (φ:Ssample→(Fin 3→ℝ))(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)
    (hUnique:∀ᶠ v in 𝓝 (0:Ssample),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (P:ℕ)(hP:∀i t,|lift i t|≤(P:ℤ))
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκ:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (u:ℝ)(hu:0<u)(hOld3:rawTopActualC3PriorWeighted432 old3 u)
    (hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (r:RawTopNativeQuarticLiftedRoot432)(q:Fin 4→RawTopNativeLiftedAllSlot432):
    CauchySeq (fun n:ℕ=>rawTopNativeActualQuarticRootExpansion432 step D δF δQ Cn rad a b hδQ steps row cut old3 old4 n
      (rawTopNativeQuarticRootPeriodize432 step n r) (fun i=>rawTopNativeJointAllPeriodize432 (NF n) (MC n) (q i))):=by
  cases r with
  | inl rr=>
    cases rr with
    | inl rr=>
      rcases rr with ⟨h,x⟩
      have hh:=rawTopNativeActualFineP4ZeroExtendPhysicalCauchy432 step J steps hA hJ κmin hmin hκ row hRow cut h x q
      simp_rw [rawTopNativeActualRootCenterCast432 step] at hh
      exact hh
    | inr rr=>
      cases rr with
      | inl rr=>
        rcases rr with ⟨h,x⟩
        have hh:=rawTopNativeActualPriorC3QuarticZeroExtendPhysicalCauchy432 step u hu old3 hOld3 cut h x q
        simp_rw [rawTopNativeActualRootZeroCast432 step] at hh
        exact hh
      | inr rr=>
        rcases rr with ⟨h,x⟩
        have hh:=rawTopNativeActualPriorC4LeadingZeroExtendPhysicalCauchy432 step u hu old4 hOld4 cut h x q
        simp_rw [rawTopNativeActualRootZeroCast432 step] at hh
        exact hh
  | inr rr=>
    rcases rr with ⟨x,j⟩
    have hh:=rawTopNativeActualNoiseOrderedTensorCanonicalCauchy432 step D δF δQ Cn rad a b hδQ 4 q x j lift hLift hInj hδ hsmall hQpos K hCert
      ψ h0 hψ hUniq φ hφ0 hφ hUnique P hP
    exact rawTopNativeRealCauchyMul432 _ _ (rawTopNativeRealCauchyConst432 (step.κ/2)) hh
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualQuarticRootExpansionCauchy432
end Step17Source.Occupied.Marked
