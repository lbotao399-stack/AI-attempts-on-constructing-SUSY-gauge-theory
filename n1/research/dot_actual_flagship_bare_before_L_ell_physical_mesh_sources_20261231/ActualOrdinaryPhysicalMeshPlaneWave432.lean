import ActualOrdinaryStationaryFullPhysicalJet432
import ActualPhysicalSymbolCoverFourier432

/-! Literal periodic physical mesh wave and actual integer lifted
endpoint. No nearest image or AP phase is used on gauge cochains.
The centered chart factor is a fixed physical phase and cancels
from the shift identity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ+}

def actualPhysicalMeshMomentum432 (N:ℕ+)(m:LiftVector):Momentum:=
  fun i=>2*Real.pi*(m i:ℝ)/(N.val:ℝ)

def actualPhysicalCenteredMeshWave432 (N:ℕ+)(m:LiftVector)(c:ℤ)
    (x:Paper.Lattice N):ℂ:=
  ∏i:Fin 4,Complex.exp (Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)*
    (((x i).val:ℂ)-(c:ℂ)))

/-- True integer lifted displacement: the physical ZMod endpoint
differs from the lifted representative by an actual N multiple. -/
theorem actualOrdinaryPeriodicLiftInteger432 (x:Paper.Lattice N)(z:LiftVector)(i:Fin 4):
    ∃d:ℤ,((actualOrdinaryPeriodicLift x z i).val:ℤ)=
      ((x i).val:ℤ)+z i+(N.val:ℤ)*d:=by
  have h:((((x i).val:ℤ)+z i:ℤ):ZMod N.val)=
      (((actualOrdinaryPeriodicLift x z i).val:ℤ):ZMod N.val):=by
    push_cast
    simp [actualOrdinaryPeriodicLift,ZMod.natCast_zmod_val]
  obtain ⟨d,hd⟩: (N.val:ℤ)∣
      ((actualOrdinaryPeriodicLift x z i).val:ℤ)-(((x i).val:ℤ)+z i):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  exact ⟨d,by linarith⟩

theorem actualPhysicalCenteredMeshWaveShift432 (m:LiftVector)(c:ℤ)
    (x:Paper.Lattice N)(z:LiftVector):
    actualPhysicalCenteredMeshWave432 N m c (actualOrdinaryPeriodicLift x z)=
      actualPhysicalCenteredMeshWave432 N m c x*
      Complex.exp (Complex.I*(dotLift (actualPhysicalMeshMomentum432 N m) z:ℂ)):=by
  unfold actualPhysicalCenteredMeshWave432
  unfold dotLift
  push_cast
  rw [Finset.mul_sum,Complex.exp_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨d,hd⟩:=actualOrdinaryPeriodicLiftInteger432 x z i
  have hdC:((actualOrdinaryPeriodicLift x z i).val:ℂ)=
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

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalCenteredMeshWaveShift432
