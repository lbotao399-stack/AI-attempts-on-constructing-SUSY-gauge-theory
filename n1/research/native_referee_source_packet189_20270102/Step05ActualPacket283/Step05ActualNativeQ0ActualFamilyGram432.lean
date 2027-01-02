import Step05ActualNativeQ0ActualFamily432
import Step05ActualNativeP2ActualFamily432
import Step05ActualNativeActualQ0WeightedInverse432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Topology ContDiff
open Filter
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance q0GramFamN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance q0GramFamM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance q0GramFamDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
variable (a:∀n:ℕ,Site (MC n).val→TagA)(b:∀n:ℕ,Link (MC n).val→TagB)
variable (hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)
variable (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
local notation "C"=>rawTopNativeP2ExpansionMatrix432 step D δF δQ Cn rad a b hδQ steps row cut hcap
local notation "LL"=>rawTopNativeL0ExpansionMatrix432 step D δF δQ Cn rad
local notation "Q0"=>rawTopNativeActualQ0ExpansionMatrix432 step D δF δQ Cn rad a b hδQ steps row cut
theorem rawTopNativeActualQ0ExpansionGram432
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(K:ℕ)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (hcd:0<row.cdfine)(hκ:0<step.κ):
    ∀ᶠ n:ℕ in atTop,Q0 n=(C n)ᵀ*C n+(LL n)ᵀ*LL n:=by
  filter_upwards [hCert] with n hn
  obtain ⟨ψ,hψ0,hψ,he⟩:=hn.center
  have hQ:=rawTopNativeJointqGram432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad (a n) (b n) hδQ
      ψ hψ0 hψ he hδ hsmall hQpos steps row (rawTopNativeP2ExpansionCut432 step cut n) hcd.le hκ.le hcap
  unfold rawTopNativeActualQ0ExpansionMatrix432 rawTopOriginalQ0432
  rw [hQ] <;> rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualQ0ExpansionGram432
