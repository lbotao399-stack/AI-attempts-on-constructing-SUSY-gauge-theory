import ActualOldNativeWaveEndpointCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
theorem actualOldNativeWaveOffsetLinePhase432(m:LiftVector)(x:Site N.val)
    (z:LiftVector)(i:Fin 4)(j:ℕ):
    actualOldNativePeriodicWave432 m (endSigned x (canonicalRoute (z+Pi.single i (j:ℤ))))=
      actualOldNativePeriodicWave432 m x*
        Complex.exp (Complex.I*(∑u:Fin 4,(actualPhysicalMeshMomentum432 N m u:ℂ)*(z u:ℂ)))*
        Complex.exp (Complex.I*(j:ℂ)*(actualPhysicalMeshMomentum432 N m i:ℂ)):=by
  rw [actualOldNativeWaveLiftShift432]
  unfold dotLift
  push_cast
  have hs:(∑u:Fin 4,(actualPhysicalMeshMomentum432 N m u:ℂ)*
      (((z+(Pi.single i (j:ℤ):LiftVector)) u:ℤ):ℂ))=
      (∑u:Fin 4,(actualPhysicalMeshMomentum432 N m u:ℂ)*(z u:ℂ))+
        (actualPhysicalMeshMomentum432 N m i:ℂ)*(j:ℂ):=by
    simp only [Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro u _ h;simp [Pi.single_eq_of_ne h]
    · simp
  rw [hs,mul_add,Complex.exp_add]
  rw [←mul_assoc]
  congr 1
  congr 1
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWaveOffsetLinePhase432
