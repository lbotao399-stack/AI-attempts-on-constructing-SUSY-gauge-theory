import ActualOldNativePotentialModes432
import ActualOldNativePhysicalCurlMode432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
def actualOldNativeGradient432(φ:Site M.val→Fin 3→ℂ)(y:Site M.val)(i:Fin 4)(c:Fin 3):ℂ:=
  φ (advance y i) c-φ y c
theorem actualOldNativeGradientModes432(φ:Site M.val→Fin 3→ℂ)(y:Site M.val)(i:Fin 4)(c:Fin 3):
    actualOldNativeGradient432 φ y i c=
      ∑a:HistAlias M.val,actualOldNativeDFT432 M a y*
        histQ (fun j=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) j:ℂ)) i*actualOldNativeFieldAmp432 M (fun y=>φ y c) a:=by
  unfold actualOldNativeGradient432
  rw [actualOldNativeFieldModeExpansion432 M (fun y=>φ y c) (advance y i),
    actualOldNativeFieldModeExpansion432 M (fun y=>φ y c) y,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold actualOldNativeDFT432 histQ
  rw [actualOldNativeWaveAdvance432]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGradientModes432
