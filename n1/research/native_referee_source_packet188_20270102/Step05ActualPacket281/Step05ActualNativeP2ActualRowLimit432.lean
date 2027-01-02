import Step05ActualNativeP2ActualNoiseRowLimit432
import Step05ActualNativeP2ActualFineRowLimit432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators Topology
open Filter
set_option maxHeartbeats 3000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance p2WholeLimitN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance p2WholeLimitM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance p2WholeLimitDecEq(n:ℕ):DecidableEq (RawTopNativeJointExpand432 step n):=Classical.decEq _
local instance p2WholeLimitDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
variable (a:∀n:ℕ,Site (MC n).val→TagA)(b:∀n:ℕ,Link (MC n).val→TagB)
variable (hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)
variable (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
local notation "C"=>rawTopNativeP2ExpansionMatrix432 step D δF δQ Cn rad a b hδQ steps row cut hcap
local notation "center"=>rawTopNativeP2ExpansionCenterLift432 step
local notation "cutF"=>rawTopNativeP2ExpansionCut432 step cut
local notation "centerF"=>rawTopNativeP2ExpansionCenter432 step
local notation "Draw"=>Fin step.J→Fin 4→Fin step.L

theorem rawTopNativeP2ActualRowExpandingCauchy432
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K:ℕ)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκ:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (x y:LiftVector)(r:RawTopNativeP2RowCellLabel432 step.L)(s:RawTopBlochSlot432 step.L)(d:Fin 3):
    CauchySeq (rawTopNativeP2RowJointExpandEntry432 step cutF centerF C x y r s d):=by
  cases r with
  | inl a0=>
    rcases a0 with ⟨h,r,f,c,k⟩
    exact rawTopNativeP2ActualFineRowExpandingCauchy432 step D δF δQ Cn rad a b hδQ steps row cut hcap J hA hJ κmin hmin hκ hRow x y h r f c k s d
  | inr a0=>
    rcases a0 with ⟨j,c⟩
    exact rawTopNativeP2ActualNoiseRowExpandingCauchy432 step D δF δQ Cn rad a b hδQ steps row cut hcap hδ hsmall hQpos K hCert x y j c s d
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2ActualRowExpandingCauchy432
