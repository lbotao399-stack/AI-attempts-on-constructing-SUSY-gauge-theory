import XuGap.NativeActualFieldFlatten947
namespace XuGap.NativeActualEucFieldCore947
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix
open XuGap.NativeActualFieldFlatten947
open XuGap.NativeReflectedGrid947
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift

/-- The exact same site, colour and spin ordering, with raw mass.
The source uses an ordinary function module, not a bogus sup norm. -/
def fieldEuc {n:ℕ} [NeZero n] (v:Grid n→ActualNativeQColor.SC):EuclideanSpace ℂ (FullIndex n):=
  (WithLp.equiv 2 (FullIndex n→ℂ)).symm (flattenField v)

def eucField {n:ℕ} [NeZero n] (x:EuclideanSpace ℂ (FullIndex n)):Grid n→ActualNativeQColor.SC:=
  unflattenField ((WithLp.equiv 2 (FullIndex n→ℂ)) x)

theorem fieldEuc_left {n:ℕ} [NeZero n] (v:Grid n→ActualNativeQColor.SC):eucField (fieldEuc v)=v:=by
  unfold eucField fieldEuc
  rw [Equiv.apply_symm_apply,flattenField_inverse]

theorem fieldEuc_right {n:ℕ} [NeZero n] (x:EuclideanSpace ℂ (FullIndex n)):fieldEuc (eucField x)=x:=by
  unfold fieldEuc eucField
  rw [unflattenField_inverse,Equiv.symm_apply_apply]


end
end XuGap.NativeActualEucFieldCore947
#print axioms XuGap.NativeActualEucFieldCore947.fieldEuc_left
#print axioms XuGap.NativeActualEucFieldCore947.fieldEuc_right
