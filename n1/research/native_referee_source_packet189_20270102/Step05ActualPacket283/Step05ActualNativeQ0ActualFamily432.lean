import Step05ActualNativeL0ActualFamilyLimit432
import Step05ActualNativeP2ActualFamily432
import Step05ActualNativeActualQ0WeightedInverse432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Topology ContDiff
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance q0ActualFamN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance q0ActualFamM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance q0ActualFamDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
variable (a:∀n:ℕ,Site (MC n).val→TagA)(b:∀n:ℕ,Link (MC n).val→TagB)
variable (hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)
def rawTopNativeActualQ0ExpansionMatrix432(n:ℕ):
    Matrix (RawTopNativeJointExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ:=
  rawTopOriginalQ0432 (hNM:=show (NF n).val=step.L*(MC n).val from rfl) (D n).T (D n).aD (D n).mD (D n).dD
    δF δQ Cn rad (a n) (b n) hδQ steps row (rawTopNativeP2ExpansionCut432 step cut n)
end Step17Source.Occupied.Marked
