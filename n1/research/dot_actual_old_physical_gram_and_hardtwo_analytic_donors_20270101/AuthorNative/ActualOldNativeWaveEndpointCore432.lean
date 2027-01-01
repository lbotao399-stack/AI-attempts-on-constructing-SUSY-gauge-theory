import ActualOldUncutPhysicalNativeDFTCore432
import ActualOldNativeCenteredForestCoordinateCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
def actualOldNativePeriodicLift432 (x:NativeSite N.val)(z:LiftVector):NativeSite N.val:=
  fun i=>x i+(z i:ZMod N.val)
/-- True integer lifted displacement: the physical ZMod endpoint
differs from the lifted representative by an actual N multiple. -/
theorem actualOldNativePeriodicLift432Integer432 (x:NativeSite N.val)(z:LiftVector)(i:Fin 4):
    ∃d:ℤ,((actualOldNativePeriodicLift432 x z i).val:ℤ)=
      ((x i).val:ℤ)+z i+(N.val:ℤ)*d:=by
  have h:((((x i).val:ℤ)+z i:ℤ):ZMod N.val)=
      (((actualOldNativePeriodicLift432 x z i).val:ℤ):ZMod N.val):=by
    push_cast
    simp [actualOldNativePeriodicLift432,ZMod.natCast_zmod_val]
  obtain ⟨d,hd⟩: (N.val:ℤ)∣
      ((actualOldNativePeriodicLift432 x z i).val:ℤ)-(((x i).val:ℤ)+z i):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  exact ⟨d,by linarith⟩

theorem actualPhysicalCenteredMeshWaveShift432 (m:LiftVector)(c:ℤ)
    (x:NativeSite N.val)(z:LiftVector):
    actualPhysicalCenteredMeshWave432 N m c (actualOldNativePeriodicLift432 x z)=
      actualPhysicalCenteredMeshWave432 N m c x*
      Complex.exp (Complex.I*(dotLift (actualPhysicalMeshMomentum432 N m) z:ℂ)):=by
  unfold actualPhysicalCenteredMeshWave432
  unfold dotLift
  push_cast
  rw [Finset.mul_sum,Complex.exp_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨d,hd⟩:=actualOldNativePeriodicLift432Integer432 x z i
  have hdC:((actualOldNativePeriodicLift432 x z i).val:ℂ)=
      ((x i).val:ℂ)+(z i:ℂ)+(N.val:ℂ)*(d:ℂ):=by exact_mod_cast hd
  rw [hdC]
  have hN:(N.val:ℂ)≠0:=by exact_mod_cast N.pos.ne'
  have hPhase:Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)*
      (((x i).val:ℂ)+(z i:ℂ)+(N.val:ℂ)*(d:ℂ)-(c:ℂ))=
    Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)*(((x i).val:ℂ)-(c:ℂ))+
      Complex.I*((actualPhysicalMeshMomentum432 N m i:ℂ)*(z i:ℂ))+
        (((m i*d):ℤ):ℂ)*(2*Real.pi*Complex.I):=by
    unfold actualPhysicalMeshMomentum432
    push_cast
    field_simp [hN] <;> ring
  rw [hPhase,Complex.exp_add,Complex.exp_add,Complex.exp_int_mul,
    Complex.exp_two_pi_mul_I,one_zpow,mul_one]


theorem actualOldNativeCanonicalEndpoint432(x:Site N.val)(z:LiftVector):
    toNativeSite (endSigned x (canonicalRoute z))=actualOldNativePeriodicLift432 (toNativeSite x) z:=by
  funext j
  change actualOldNativeCoord432 (endSigned x (canonicalRoute z)) j=_
  rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
  rfl

theorem actualOldNativeWaveLiftShift432(m z:LiftVector)(x:Site N.val):
    actualOldNativePeriodicWave432 m (endSigned x (canonicalRoute z))=
      actualOldNativePeriodicWave432 m x*
        Complex.exp (Complex.I*(dotLift (actualPhysicalMeshMomentum432 N m) z:ℂ)):=by
  unfold actualOldNativePeriodicWave432
  rw [actualOldNativeCanonicalEndpoint432]
  exact actualPhysicalCenteredMeshWaveShift432 m 0 (toNativeSite x) z

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldNativeWaveLiftShift432
