import Step05ActualNativeOriginalA0StoredMatrixCore432
import Step05ActualNativeFineClassicalUnified432
import ActualOldFrameExpGroupCore432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
abbrev ActualFrameInput (n:ℕ):=Link n×Fin 3→ℝ
variable {n:ℕ}[NeZero n]
def actualOldPhysicalInsertedField432(U:Config n)(a:ActualFrameInput n):Config n:=
  fun e=>actualFrameExpGroup (fun c=>a (e,c))*U e
end Step17Source.Occupied.HardTwo
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
def rawTopNativeExpandCoarse432(n:ℕ):ℕ+:=⟨n+1,Nat.succ_pos n⟩
def rawTopNativeExpandFine432(step:ActualOrdinaryHistoryStep)(n:ℕ):ℕ+:=⟨step.L*(n+1),Nat.mul_pos step.hL (Nat.succ_pos n)⟩
abbrev RawTopActualJointAllInput432(N M:ℕ+):Type:=
  ActualFrameInput N.val×((Site M.val×Fin 3→ℝ)×ActualFrameInput M.val)

variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
def rawTopNativeP2ExpansionCut432(cut:LiftVector)(n:ℕ):RawTopOrdinaryCoordinate432 (NF n):=
  fun j=>(cut j:ZMod (NF n).val)
def rawTopNativeP2ExpansionCenterLift432:LiftVector:=fun _=>(((step.L-1)/2:ℕ):ℤ)
def rawTopNativeP2ExpansionCenter432(n:ℕ):RawTopOrdinaryCoordinate432 (NF n):=
  rawTopNativeP2ExpansionCut432 step (rawTopNativeP2ExpansionCenterLift432 step) n

end Step17Source.Occupied.Marked
