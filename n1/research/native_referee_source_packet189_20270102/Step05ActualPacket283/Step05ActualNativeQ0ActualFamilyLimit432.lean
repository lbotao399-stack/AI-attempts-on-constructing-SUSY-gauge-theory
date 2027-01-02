import Step05ActualNativeQ0ActualFamilyGram432
import Step05ActualNativeP2ActualFamilyWeighted432
import Step05ActualNativeP2ActualRowLimit432
import Step05ActualNativeL0ActualFamilyWeighted432
import Step05ActualNativeGaugeCompletionGramCauchy432
import Step05ActualNativeP2ActualFamily432
import Step05ActualNativeActualQ0WeightedInverse432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators Topology ContDiff
open Filter
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
set_option maxHeartbeats 2000000
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance q0LimFamN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance q0LimFamM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance q0LimFamDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local instance q0LimFamMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
variable (a:∀n:ℕ,Site (MC n).val→TagA)(b:∀n:ℕ,Link (MC n).val→TagB)
variable (hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)
variable (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
local notation "C"=>rawTopNativeP2ExpansionMatrix432 step D δF δQ Cn rad a b hδQ steps row cut hcap
local notation "LL"=>rawTopNativeL0ExpansionMatrix432 step D δF δQ Cn rad
local notation "Q0"=>rawTopNativeActualQ0ExpansionMatrix432 step D δF δQ Cn rad a b hδQ steps row cut
include hcap in
theorem rawTopNativeActualQ0ExpansionCauchy432
    (lift:I→LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (hCover:∀r:MidResidue step.L,∃i:I,lift i=actualCenteredMidResidue step.L r)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K S:ℕ)
    (hSite:∀i,(canonicalRoute (lift i)).length≤S)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκmin:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (x y:LiftVector)(r s:RawTopBlochSlot432 step.L)(c d:Fin 3):
    CauchySeq (rawTopNativeJointExpandEntry432 step Q0 x y r s c d):=by
  let ηE:=actualOldHistUniformContourWidth432 J κmin row/8
  let ηL:=rawTopNativeL0WeightRate432 step
  let KC:=rawTopNativeP2FamilyCapConst432 step row J κmin S
  let KL:=rawTopNativeL0WeightCap432 step S K (Fintype.card I)
  have hSiteN(n:ℕ)(i:I):(canonicalRoute ((D n).T.lift i)).length≤S:=by rw [hLift];exact hSite i
  let q0:HistTwo:=⟨{0,1},by decide⟩
  have hE:0<ηE:=by
    have h:0<actualOldHistUniformContourWidth432 J κmin row/4:=(actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκmin row hRow q0 q0).1
    unfold ηE;linarith
  have hL:0<ηL:=by
    have h:= (rawTopNativeT0PhysicalSplitWeighted432 (N:=NF 0) (M:=MC 0) step rfl 1).1
    change 0<rawTopNativeT0PhysicalSplitRate432 step/2
    positivity
  have hCapC:=rawTopNativeP2ActualFamilyWeighted432 step D δF δQ Cn rad a b hδQ steps row cut hcap hδ hsmall hQpos K S hCert hSiteN
      J hA hJ κmin hmin hκmin hRow ηE hE.le le_rfl
  have hCapL:=rawTopNativeActualL0ExpansionWeighted432 step D δF δQ Cn rad hδ hsmall K S hSiteN hCert
  have hKC:0≤KC:=by obtain ⟨n,hn⟩:=eventually_atTop.mp hCapC; exact (hn n le_rfl).1
  have hKL:0≤KL:=by obtain ⟨n,hn⟩:=eventually_atTop.mp hCapL; exact (hn n le_rfl).1
  have hC:=rawTopNativeP2ActualRowExpandingCauchy432 step D δF δQ Cn rad a b hδQ steps row cut hcap hδ hsmall hQpos K hCert
      J hA hJ κmin hmin hκmin hRow
  have hLL:=rawTopNativeActualL0ExpandingCauchy432 step D δF δQ Cn rad lift hLift hInj hCover hδ hsmall K S hSite hCert
  obtain ⟨R,hR⟩:=rawTopNativeLiftedCoordinateListBound432 [x,y]
  have hCG:=rawTopNativeP2RowGramCauchy432 step (rawTopNativeP2ExpansionCut432 step cut) (rawTopNativeP2ExpansionCenter432 step) C
      ηE KC hE hKC hCapC hC x y r s c d R (hR x (by simp)) (hR y (by simp))
  have hLG:=rawTopNativeGaugeCompletionGramCauchy432 step LL ηL KL hL hKL hCapL hLL x y r s c d R (hR x (by simp)) (hR y (by simp))
  have hsum:=rawTopNativeRealCauchyAdd432 _ _ hCG hLG
  obtain ⟨v,hv⟩:=cauchySeq_tendsto_of_complete hsum
  have he:=rawTopNativeActualQ0ExpansionGram432 step D δF δQ Cn rad a b hδQ steps row cut hcap hδ hsmall hQpos K hCert hcd hκ
  have he':∀ᶠ n:ℕ in atTop,rawTopNativeJointExpandEntry432 step (fun n=>(C n)ᵀ*C n) x y r s c d n+
    rawTopNativeJointExpandEntry432 step (fun n=>(LL n)ᵀ*LL n) x y r s c d n=rawTopNativeJointExpandEntry432 step Q0 x y r s c d n:=by
    filter_upwards [he] with n hn
    unfold rawTopNativeJointExpandEntry432
    change _ = Q0 n _ _
    rw [hn,Matrix.add_apply]
  exact (Tendsto.congr' he' hv).cauchySeq
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualQ0ExpansionCauchy432
