import OriginalActualPhysicalFlatSymbolEntry851
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativePathEdit948
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualFrameFlatReverseSum432 (A:Cochain n)(x:Site n)(p:List Step):
    sumSigned A (endSigned x p) (reverseGaugeRoute p)= -sumSigned A x p:=by
  induction p generalizing x with
  | nil=>simp [reverseGaugeRoute,sumSigned,endSigned]
  | cons s p ih=>
    simp only [reverseGaugeRoute,endSigned,sumSigned,sumSigned_append,ih]
    rw [actualGaugeReverseEnd]
    rcases s with j|j
    all_goals simp [stepVal,stepEnd,reverseStep,retreat_advance,advance_retreat] <;> ring
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameFlatReverseSum432
