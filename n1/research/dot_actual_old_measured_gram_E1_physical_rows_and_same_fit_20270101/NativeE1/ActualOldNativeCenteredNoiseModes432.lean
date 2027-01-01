import ActualOldNativeStraightPotentialExpansion432
import ActualOldNativeGradientModes432
import ActualOldUncutCenteredModeSuperpositionUnified432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
def actualOldNativeFlatNoise432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (A:Site N.val→Fin 4×Fin 3→ℂ)(B:Site M.val→Fin 4×Fin 3→ℂ)
    (φ:Site M.val→Fin 3→ℂ)(q:BC (RegisteredBond M.val)):ℂ:=
  (Real.sqrt step.κ:ℂ)*(B q.1.1 (q.1.2,q.2)-
    actualOldNativeStraightLinear432 step hNM A q.1.1 q.1.2 q.2-
    actualOldNativeGradient432 φ q.1.1 q.1.2 q.2)
theorem actualOldNativeNoiseModes432(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (hOdd:step.L%2=1)(A:Site N.val→Fin 4×Fin 3→ℂ)(B:Site M.val→Fin 4×Fin 3→ℂ)
    (φ:Site M.val→Fin 3→ℂ)(q:BC (RegisteredBond M.val)):
    actualOldNativeFlatNoise432 step hNM A B φ q=
      actualOldCompleteNoiseLinearModes432 step
        (actualOldNativeFinePotentialAmp432 step.L step.hL hNM A)
        (actualOldNativeCoarsePotentialAmp432 B)
        (fun a c=>actualOldNativeFieldAmp432 M (fun y=>φ y c) a) q:=by
  unfold actualOldNativeFlatNoise432
  rw [actualOldNativeCoarsePotentialModeExpansion432 B,
    actualOldNativeStraightPotentialExpansion432 step hNM hOdd,
    actualOldNativeGradientModes432]
  unfold actualOldCompleteNoiseLinearModes432 actualOldCoarseLinearNoiseMode432
  simp only [mul_sub,Finset.mul_sum,mul_assoc]
  rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeNoiseModes432
