import Step05ActualNativeQ0ActualFamilyLimit432
import Step05ActualNativeQ0ActualFamilyInverseCaps432
import Step05ActualNativeJointInverseEventuallyCauchy432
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
local instance q0InvLimFamN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance q0InvLimFamM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance q0InvLimFamDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local instance q0InvLimFamMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
local instance q0InvLimFamDec(n:ℕ):DecidableEq (RawTopNativeJointExpand432 step n):=Classical.decEq _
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
theorem rawTopNativeActualQ0ExpansionInverseCauchy432
    (lift:I→LiftVector)(hLift:∀n,(D n).T.lift=lift)(hInj:Function.Injective lift)
    (hCover:∀r:MidResidue step.L,∃i:I,lift i=actualCenteredMidResidue step.L r)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K S:ℕ)
    (hSite:∀i,(canonicalRoute (lift i)).length≤S)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκmin:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (x y:LiftVector)(r s:RawTopBlochSlot432 step.L)(c d:Fin 3):
    CauchySeq (rawTopNativeJointExpandEntry432 step (fun n=>(Q0 n)⁻¹) x y r s c d):=by
  let σ:=min (rawTopNativeL0WeightRate432 step) (actualOldHistUniformContourWidth432 J κmin row/8)
  let ρ:=rawTopNativeActualQ0ExpansionInverseRate432 step row J κmin S K (Fintype.card I)
  let B:=rawTopNativePhysicalQ0WeightedCap432 step J κmin row S K (Fintype.card I)
  let BI:=rawTopNativeActualQ0ExpansionInverseCap432 step row J κmin S K (Fintype.card I)
  have hSiteN(n:ℕ)(i:I):(canonicalRoute ((D n).T.lift i)).length≤S:=by rw [hLift];exact hSite i
  have hCap:=rawTopNativeActualQ0ExpansionInverseCaps432 step D δF δQ Cn rad a b hδQ steps row cut hcap
    hδ hsmall hQpos K S hSiteN hCert J hA hJ κmin hmin hκmin hRow hcd hκ
  obtain ⟨m,hm⟩:=eventually_atTop.mp hCap
  have h:=hm m le_rfl
  have hρ:0<ρ:=h.1
  have hσ:0<σ:=h.2.1
  have hBI:0≤BI:=h.2.2.2.2.1.1
  have hB:0≤B:=h.2.2.2.2.2.1
  obtain ⟨R,hR⟩:=rawTopNativeLiftedCoordinateListBound432 [x,y]
  refine rawTopNativeJointInverseEventuallyCauchy432 step Q0 (fun n=>(Q0 n)⁻¹) ρ σ BI B hρ hσ.le hBI hB ?_ ?_ x y r s c d R (hR x (by simp)) (hR y (by simp))
  · exact hCap.mono fun n hn=>hn.2.2
  · exact rawTopNativeActualQ0ExpansionCauchy432 step D δF δQ Cn rad a b hδQ steps row cut hcap lift hLift hInj hCover hδ hsmall hQpos
      K S hSite hCert J hA hJ κmin hmin hκmin hRow hcd hκ
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualQ0ExpansionInverseCauchy432
