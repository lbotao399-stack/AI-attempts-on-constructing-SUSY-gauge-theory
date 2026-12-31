import ActualOrdinaryPhysicalQ1Mesh432
import ActualOrdinaryJointPhysicalGaugeRows432

/-! Actual complete signed-coordinate channel on the physical
stored-link mesh: signed axis permutation and negative predecessor
phase, both exact modulo the physical period. No AP phase. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ+}

def actualPhysicalSignedMeshIndex432 (h:ActualOrdinaryStationaryChannel)
    (m:LiftVector):LiftVector:=
  fun i=>if h.2 i then m (h.1 i) else -m (h.1 i)

theorem actualPhysicalMeshWaveIntegerCoords432 (m r:LiftVector)(c:ℤ):
    actualPhysicalCenteredMeshWave432 N m c (fun i=>(r i:ZMod N.val))=
      Complex.exp (Complex.I*∑i:Fin 4,(actualPhysicalMeshMomentum432 N m i:ℂ)*
        ((r i:ℂ)-(c:ℂ))) :=by
  have he:(fun i=>(r i:ZMod N.val))=actualOrdinaryPeriodicLift (0:Paper.Lattice N) r:=by
    funext i
    simp [actualOrdinaryPeriodicLift]
  rw [he,actualPhysicalCenteredMeshWaveShift432]
  unfold actualPhysicalCenteredMeshWave432 dotLift
  rw [←Complex.exp_sum,←Complex.exp_add]
  congr 1
  push_cast
  simp only [Pi.zero_apply,ZMod.val_zero,Nat.cast_zero,zero_sub]
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualPhysicalSignedSiteMesh432 (m:LiftVector)(c:ℤ)
    (h:ActualOrdinaryStationaryChannel)(x:Paper.Lattice N):
    actualPhysicalCenteredMeshWave432 N m c
      (actualOrdinarySignedSite (fun _=>(c:ZMod N.val)) h x)=
    actualPhysicalCenteredMeshWave432 N (actualPhysicalSignedMeshIndex432 h m) c x:=by
  let r:LiftVector:=fun j=>c+(if h.2 (h.1.symm j) then
      ((x (h.1.symm j)).val:ℤ)-c else -(((x (h.1.symm j)).val:ℤ)-c))
  have he:actualOrdinarySignedSite (fun _=>(c:ZMod N.val)) h x=
      fun j=>(r j:ZMod N.val):=by
    funext j
    unfold actualOrdinarySignedSite r
    by_cases hh:h.2 (h.1.symm j) <;> simp [hh,Int.cast_add,Int.cast_sub,Int.cast_neg,ZMod.natCast_zmod_val]
  have hx:x=(fun j=>(((x j).val:ℤ):ZMod N.val)):=by
    funext j; simp [ZMod.natCast_zmod_val]
  rw [he,actualPhysicalMeshWaveIntegerCoords432,hx,actualPhysicalMeshWaveIntegerCoords432]
  congr 1
  have hp:∀i,(actualPhysicalMeshMomentum432 N (actualPhysicalSignedMeshIndex432 h m) i:ℂ)=
      if h.2 i then (actualPhysicalMeshMomentum432 N m (h.1 i):ℂ)
      else -(actualPhysicalMeshMomentum432 N m (h.1 i):ℂ):=by
    intro i
    unfold actualPhysicalMeshMomentum432 actualPhysicalSignedMeshIndex432
    split <;> push_cast <;> ring
  rw [←h.1.sum_comp (fun j=>(actualPhysicalMeshMomentum432 N m j:ℂ)*((r j:ℂ)-(c:ℂ)))]
  apply Finset.sum_congr rfl
  intro i _
  unfold r
  rw [hp]
  simp [Equiv.symm_apply_apply]
  split <;> push_cast <;> ring

theorem actualPhysicalMeshNegativeStep432 (m:LiftVector)(c:ℤ)(x:Paper.Lattice N)(i:Fin 4):
    actualPhysicalCenteredMeshWave432 N m c (x-Paper.unitStep i)=
      actualPhysicalCenteredMeshWave432 N m c x*
        Complex.exp (-Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)):=by
  have he:x-Paper.unitStep i=actualOrdinaryPeriodicLift x (Pi.single i (-1:ℤ)):=by
    funext j
    by_cases h:j=i <;> simp [actualOrdinaryPeriodicLift,Paper.unitStep,Pi.single_apply,h,Pi.sub_apply,sub_eq_add_neg]
  rw [he,actualPhysicalCenteredMeshWaveShift432]
  unfold dotLift
  simp [Pi.single_apply,Finset.sum_ite_eq',mul_neg]

def actualOrdinaryComplexSignedPotential432 (center:Paper.Lattice N)
    (h:ActualOrdinaryStationaryChannel)(A:actualPhysicalComplexPotential432 N):
    actualPhysicalComplexPotential432 N:=
  fun e=>
    let x:=actualOrdinarySignedSite center h e.1.1
    let i:=h.1 e.1.2
    if h.2 e.1.2 then A ((x,i),e.2)
    else -A ((x-Paper.unitStep i,i),e.2)

def actualPhysicalSignedAmplitude432 (m:LiftVector)(h:ActualOrdinaryStationaryChannel)
    (v:Fin 4×Fin 3→ℂ)(i:Fin 4×Fin 3):ℂ:=
  if h.2 i.1 then v (h.1 i.1,i.2)
  else -Complex.exp (-Complex.I*(actualPhysicalMeshMomentum432 N m (h.1 i.1):ℂ))*
    v (h.1 i.1,i.2)

theorem actualOrdinaryComplexSignedReal432 (center:Paper.Lattice N)
    (h:ActualOrdinaryStationaryChannel)(A:FirstStationaryPotential N)(e:(Paper.Lattice N×Fin 4)×Fin 3):
    actualOrdinaryComplexSignedPotential432 center h (fun e=>(A e:ℂ)) e=
      (actualOrdinarySignedPotential center h A e:ℂ):=by
  unfold actualOrdinaryComplexSignedPotential432 actualOrdinarySignedPotential
  split <;> push_cast <;> rfl

theorem actualOrdinaryComplexSignedMeshRead432 (m:LiftVector)(c:ℤ)
    (h:ActualOrdinaryStationaryChannel)(v:Fin 4×Fin 3→ℂ)(e:(Paper.Lattice N×Fin 4)×Fin 3):
    actualOrdinaryComplexSignedPotential432 (fun _=>(c:ZMod N.val)) h
      (fun a=>actualPhysicalCenteredMeshWave432 N m c a.1.1*v (a.1.2,a.2)) e=
      actualPhysicalCenteredMeshWave432 N (actualPhysicalSignedMeshIndex432 h m) c e.1.1*
        actualPhysicalSignedAmplitude432 (N:=N) m h v (e.1.2,e.2):=by
  unfold actualOrdinaryComplexSignedPotential432 actualPhysicalSignedAmplitude432
  split
  · rw [actualPhysicalSignedSiteMesh432]
  · rw [actualPhysicalMeshNegativeStep432,actualPhysicalSignedSiteMesh432]
    ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryComplexSignedMeshRead432
