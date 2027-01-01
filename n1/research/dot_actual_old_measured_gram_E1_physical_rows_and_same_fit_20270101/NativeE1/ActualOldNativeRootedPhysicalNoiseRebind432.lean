import ActualOldNativeRecordStraightRebind432
import ActualOldNativeCenteredNoiseModes432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- The actual same shared ordered root response fixes one scalar
endpoint potential per physical color, NOT one arbitrary value per
bond. The selected preliminary order has cancelled. -/
def actualOldNativeRecordColorPotential432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (G:ActualOldSharedRootRecords432 (I:=I) (J:=step.J) step.hL hNM)
    (A:Site N.val→Fin 4×Fin 3→ℝ)(y:Site M.val)(c:Fin 3):ℂ:=
  actualOldNativeSharedRootPotential432 G (fun q=>A q.1 (q.2,c)) y
theorem actualOldNativeRootedRecordStraightGradient432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (G:ActualOldSharedRootRecords432 (I:=I) (J:=step.J) step.hL hNM)
    (A:Site N.val→Fin 4×Fin 3→ℝ)(y:Site M.val)(i:Fin 4)(c:Fin 3):
    (actualFirstRecordRootedBondLinear432 (G.D y i) (fun q=>A q.1 (q.2,c)):ℂ)=
      actualOldNativeStraightLinear432 step hNM (fun x q=>(A x q:ℂ)) y i c+
      actualOldNativeGradient432 (actualOldNativeRecordColorPotential432 step hNM G A) y i c:=by
  rw [actualOldNativeSharedRootGradient432 G]
  push_cast
  rw [actualOldNativeRecordStraightRebind432 step hNM G A y i c]
  unfold actualOldNativeGradient432 actualOldNativeRecordColorPotential432
  ring
theorem actualOldNativeRootedPhysicalNoise432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (G:ActualOldSharedRootRecords432 (I:=I) (J:=step.J) step.hL hNM)
    (A:Site N.val→Fin 4×Fin 3→ℝ)(B0:Site M.val→Fin 4×Fin 3→ℝ)
    (q:BC (RegisteredBond M.val)):
    (Real.sqrt step.κ:ℂ)*((B0 q.1.1 (q.1.2,q.2):ℂ)-
      (actualFirstRecordRootedBondLinear432 (G.D q.1.1 q.1.2)
        (fun r=>A r.1 (r.2,q.2)):ℂ))=
      actualOldNativeFlatNoise432 step hNM (fun x i=>(A x i:ℂ)) (fun y i=>(B0 y i:ℂ))
        (actualOldNativeRecordColorPotential432 step hNM G A) q:=by
  rw [actualOldNativeRootedRecordStraightGradient432 step hNM G A]
  unfold actualOldNativeFlatNoise432
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootedRecordStraightGradient432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootedPhysicalNoise432
