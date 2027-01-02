import Step05ActualNativeP2ActualFamily432
import Step05ActualNativeActualP2ReadWeighted432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851 XuGap.ActualFrameCompletedProjector851 XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped Matrix BigOperators Topology ContDiff
open Filter
set_option maxHeartbeats 1200000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance p2FamWeightOneN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance p2FamWeightOneM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance p2FamWeightOneMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
variable (a:∀n:ℕ,Site (MC n).val→TagA)(b:∀n:ℕ,Link (MC n).val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)
variable (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
def rawTopNativeP2FamilyCapConst432(J:ℕ)(κmin:ℝ)(S:ℕ):ℝ:=
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let BF:=4*Real.exp (2*η)*Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
    let BE:=4*Real.exp (2*η)*(Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row*
      Real.sqrt (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
    let BN:=Real.exp (η*(S+step.L:ℝ))*(step.L+2:ℝ)*Real.sqrt (step.κ)
    (BF+BE+BN)*((3*(4*(step.L:ℝ)^4+1)+2*(Fintype.card HistTwo:ℝ)*(Fintype.card RawTopOrdinarySignedChannel432:ℝ)*3*(step.L:ℝ)^4+12)*nativeShellConstant (η/2))
def rawTopNativeP2ActualFamilyWeightedOne432
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K S:ℕ)
    (hSite:∀n i,(canonicalRoute ((D n).T.lift i)).length≤S)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκ:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (σ:ℝ)(hσ:0≤σ)(hση:σ≤actualOldHistUniformContourWidth432 J κmin row/8)
    (n:ℕ)(ψ:Site (MC n).val→ActualFrameInput (NF n).val→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ v in 𝓝 (0:ActualFrameInput (NF n).val),∀y,rawTopOriginalCenter432 (rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)) rad (rawTopNativeX0ExpansionInput432 step n v) y=actualFrameExpGroup (ψ y v) ∧ rawTopOriginalCenterCondition432 (rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)) rad (rawTopNativeX0ExpansionInput432 step n v) y (rawTopOriginalCenter432 (rawTopNativeX0ExpansionGeom432 step δF δQ Cn n (D n)) rad (rawTopNativeX0ExpansionInput432 step n v) y))
    (hMember:∀e:Link (MC n).val,∀d:Fin step.J→Fin 4→Fin step.L,(D n).mD e ((D n).dD e d)=(D n).T.member d) :=
  rawTopNativeActualP2ReadWeighted432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad (a n) (b n) hδQ
    ψ hψ0 hψ he hδ hsmall hQpos hMember S (hSite n) J steps hA hJ κmin hmin hκ row hRow hcap
    (rawTopNativeP2ExpansionCut432 step cut n) σ hσ hση
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2ActualFamilyWeightedOne432
