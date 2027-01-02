import Step05ActualNativeQ0ActualFamily432
import Step05ActualNativeP2ActualFamily432
import Step05ActualNativeActualQ0WeightedInverse432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeInverseShell851 XuGap.ActualResolventExponential851 XuGap.ActualPrincipalPathPower851
open scoped Matrix BigOperators Topology ContDiff
open Filter
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
set_option maxHeartbeats 2000000
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance q0InvFamN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance q0InvFamM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance q0InvFamDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local instance q0InvFamMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
local instance q0InvFamDec(n:ℕ):DecidableEq (RawTopNativeJointExpand432 step n):=Classical.decEq _
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
variable (a:∀n:ℕ,Site (MC n).val→TagA)(b:∀n:ℕ,Link (MC n).val→TagB)
variable (hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)
variable (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
local notation "Q0"=>rawTopNativeActualQ0ExpansionMatrix432 step D δF δQ Cn rad a b hδQ steps row cut
def rawTopNativeActualQ0ExpansionInverseRate432(J:ℕ)(κmin:ℝ)(S K cardI:ℕ):ℝ:=
  let σ:=min (rawTopNativeL0WeightRate432 step) (actualOldHistUniformContourWidth432 J κmin row/8)
  let C:=rawTopNativePhysicalQ0WeightedCap432 step J κmin row S K cardI
  let E:=rawTopNativePhysicalQ0EnergyBound432 step row K cardI
  let m:=(1+E)⁻¹
  let U:=C+2
  splitRate σ (1+C/U) ((U-m)/U)/2

def rawTopNativeActualQ0ExpansionInverseCap432(J:ℕ)(κmin:ℝ)(S K cardI:ℕ):ℝ:=
  let σ:=min (rawTopNativeL0WeightRate432 step) (actualOldHistUniformContourWidth432 J κmin row/8)
  let C:=rawTopNativePhysicalQ0WeightedCap432 step J κmin row S K cardI
  let E:=rawTopNativePhysicalQ0EnergyBound432 step row K cardI
  let m:=(1+E)⁻¹
  let U:=C+2
  let γ:=splitRate σ (1+C/U) ((U-m)/U)
  (U⁻¹*splitConstant σ (1+C/U) ((U-m)/U))*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant (γ/2))

include hcap in
theorem rawTopNativeActualQ0ExpansionInverseCaps432
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K S:ℕ)
    (hSite:∀n i,(canonicalRoute ((D n).T.lift i)).length≤S)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκmin:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hcd:0<row.cdfine)(hκ:0<step.κ):
    let σ:=min (rawTopNativeL0WeightRate432 step) (actualOldHistUniformContourWidth432 J κmin row/8)
    let ρ:=rawTopNativeActualQ0ExpansionInverseRate432 step row J κmin S K (Fintype.card I)
    let B:=rawTopNativePhysicalQ0WeightedCap432 step J κmin row S K (Fintype.card I)
    let BI:=rawTopNativeActualQ0ExpansionInverseCap432 step row J κmin S K (Fintype.card I)
    ∀ᶠ n:ℕ in atTop,0<ρ∧0<σ∧(Q0 n)⁻¹*Q0 n=1∧Q0 n*(Q0 n)⁻¹=1∧
      rawTopNativeRectCap432 (rawTopNativeJointAnchor432 (N:=NF n) (M:=MC n) step.L)
        (rawTopNativeJointAnchor432 (N:=NF n) (M:=MC n) step.L) ρ (Q0 n)⁻¹ BI∧
      rawTopNativeRectCap432 (rawTopNativeJointAnchor432 (N:=NF n) (M:=MC n) step.L)
        (rawTopNativeJointAnchor432 (N:=NF n) (M:=MC n) step.L) σ (Q0 n) B:=by
  intro σ ρ B BI
  filter_upwards [hCert] with n hn
  obtain ⟨ψ,hψ0,hψ,he⟩:=hn.center
  have hPos:(Q0 n).PosDef:=rawTopActualNativeQ0Positive432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad (a n) (b n) hδQ
    ψ hψ0 hψ he hδ hsmall hQpos steps row (rawTopNativeP2ExpansionCut432 step cut n) hcd hκ hcap hn.member hn.parent
  have hu:= (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  have hLo:=rawTopNativeActualQ0Weighted432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad (a n) (b n) hδQ
    ψ hψ0 hψ he hδ hsmall hQpos hn.member S (hSite n) hn.parent K hn.path J steps hA hJ κmin hmin hκmin row hRow hcap
    (rawTopNativeP2ExpansionCut432 step cut n) hcd.le hκ.le
  have hInv:=rawTopNativeActualQ0WeightedInverse432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad (a n) (b n) hδQ
    ψ hψ0 hψ he hδ hsmall hQpos hn.member S (hSite n) hn.parent K hn.path J steps hA hJ κmin hmin hκmin row hRow hcap
    (rawTopNativeP2ExpansionCut432 step cut n) hcd hκ
  refine ⟨?_,hLo.1,Matrix.nonsing_inv_mul _ hu,Matrix.mul_nonsing_inv _ hu,hInv.2,hLo.2⟩
  unfold ρ rawTopNativeActualQ0ExpansionInverseRate432
  dsimp only
  exact div_pos hInv.1 (by norm_num)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualQ0ExpansionInverseCaps432
