import Step05ActualNativeP2ActualFamily432
import Step05ActualNativeP2ActualFamilyWeightedOne432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators Topology
open Filter
set_option maxHeartbeats 1200000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance p2FamWeightN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance p2FamWeightM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance p2FamWeightMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
variable (a:∀n:ℕ,Site (MC n).val→TagA)(b:∀n:ℕ,Link (MC n).val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)
variable (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
theorem rawTopNativeP2ActualFamilyWeighted432
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K S:ℕ)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (hSite:∀n i,(canonicalRoute ((D n).T.lift i)).length≤S)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκ:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (σ:ℝ)(hσ:0≤σ)(hση:σ≤actualOldHistUniformContourWidth432 J κmin row/8):
    ∀ᶠ n:ℕ in atTop,rawTopNativeRectCap432
      (rawTopNativeP2RowAnchor432 (NF n) (MC n) step.L (rawTopNativeP2ExpansionCut432 step cut n) (rawTopNativeP2ExpansionCenter432 step n))
      (rawTopNativeJointAnchor432 (N:=NF n) (M:=MC n) step.L) σ
      (rawTopNativeP2ExpansionMatrix432 step D δF δQ Cn rad a b hδQ steps row cut hcap n)
      (rawTopNativeP2FamilyCapConst432 step row J κmin S):=by
  filter_upwards [hCert] with n hn
  obtain ⟨ψ,hψ0,hψ,he⟩:=hn.center
  have hc:rawTopNativeP2ExpansionCenter432 step n=(fun _:Fin 4=>(((step.L-1)/2:ℕ):ZMod (NF n).val)):=by
    funext j
    have hd:(((step.L-1:ℕ):ℤ)/2:ℤ)=(((step.L-1)/2:ℕ):ℤ):=(Int.natCast_ediv _ _).symm
    change ((((step.L-1:ℕ):ℤ)/2:ℤ):ZMod (NF n).val)=_
    simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ZMod (NF n).val)) hd
  rw [hc]
  exact rawTopNativeP2ActualFamilyWeightedOne432 step D δF δQ Cn rad a b hδQ steps row cut hcap hδ hsmall hQpos K S hSite
    J hA hJ κmin hmin hκ hRow σ hσ hση n ψ hψ0 hψ he hn.member
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2ActualFamilyWeighted432
