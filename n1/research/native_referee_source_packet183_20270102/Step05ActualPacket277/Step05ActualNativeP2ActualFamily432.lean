import Step05ActualNativeX0ActualFamily432
import Step05ActualNativeP2RowLiftedRead432
import Step05ActualNativeActualP2ReadPointwise432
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
local instance p2FamN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance p2FamM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance p2FamDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
def rawTopNativeP2ExpansionCut432(cut:LiftVector)(n:ℕ):RawTopOrdinaryCoordinate432 (NF n):=
  fun j=>(cut j:ZMod (NF n).val)
def rawTopNativeP2ExpansionCenterLift432:LiftVector:=fun _=>(((step.L-1)/2:ℕ):ℤ)
def rawTopNativeP2ExpansionCenter432(n:ℕ):RawTopOrdinaryCoordinate432 (NF n):=
  rawTopNativeP2ExpansionCut432 step (rawTopNativeP2ExpansionCenterLift432 step) n
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
variable (a:∀n:ℕ,Site (MC n).val→TagA)(b:∀n:ℕ,Link (MC n).val→TagB)
variable (hδQ:δQ≤1)
def rawTopNativeP2ExpansionMatrix432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:LiftVector)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))(n:ℕ):
    Matrix (RawTopNativeP2RowExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ:=
  rawTopNativeP2ReadMatrix432 (hNM:=show (NF n).val=step.L*(MC n).val from rfl) (D n).T (D n).aD (D n).mD (D n).dD
    δF δQ Cn rad (a n) (b n) hδQ steps row (rawTopNativeP2ExpansionCut432 step cut n) hcap
end Step17Source.Occupied.Marked
