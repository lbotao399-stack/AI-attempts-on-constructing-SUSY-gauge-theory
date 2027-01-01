import Step05ActualNativeSignedWaveGeometry432
import Step05ActualNativeSignedPhysicalK432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
theorem rawTopNativeWaveRetreat432(m:LiftVector)(x:Site N.val)(i:Fin 4):
    actualOldNativePeriodicWave432 m (retreat x i)=actualOldNativePeriodicWave432 m x*
      Complex.exp (-Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)):=by
  have h:=actualOldNativeWaveAdvance432 m (retreat x i) i
  rw [advance_retreat] at h
  rw [h,mul_assoc,←Complex.exp_add]
  have hz:Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)+
      -Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)=0:=by ring
  rw [hz,Complex.exp_zero,mul_one]

def rawTopNativeSignedCochain432(h:RawTopOrdinarySignedChannel432):HistSignedCoord:=
  (h.1.symm,fun j=>!(h.2 (h.1.symm j)))

theorem rawTopNativeSignedMeshMomentum432(h:RawTopOrdinarySignedChannel432)(m:LiftVector):
    (fun i=>(actualPhysicalMeshMomentum432 N (rawTopNativeSignedMesh432 h m) i:ℂ))=
      histSignedMomentum (rawTopNativeSignedCochain432 h)
        (fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)):=by
  funext i
  unfold actualPhysicalMeshMomentum432 rawTopNativeSignedMesh432 histSignedMomentum
    rawTopNativeSignedCochain432 histAxisSign
  simp only [Equiv.symm_symm,Equiv.symm_apply_apply]
  by_cases hb:h.2 i <;> simp [hb] <;> ring

def rawTopNativeSignedComplexPotential432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(A:Link N.val→Fin 3→ℂ)(e:Link N.val)(c:Fin 3):ℂ:=
  let x:=rawTopOrdinarySignedNativeSite432 N cut center h e.1
  let j:=h.1 e.2
  if h.2 e.2 then A (x,j) c else -A (retreat x j,j) c

theorem rawTopNativeSignedComplexPotentialRealRead432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(A:RawTopPhysicalPotential432 N.val)(e:Link N.val)(c:Fin 3):
    (rawTopOrdinarySignedPotential432 N cut center h A e c:ℂ)=
      rawTopNativeSignedComplexPotential432 cut center h (fun e c=>(A e c:ℂ)) e c:=by
  unfold rawTopOrdinarySignedPotential432 rawTopNativeSignedComplexPotential432
  split <;> simp

theorem rawTopNativeSignedComplexPotentialWave432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(m:LiftVector)(u:Fin 4→Fin 3→ℂ)
    (e:Link N.val)(c:Fin 3):
    let p:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
    rawTopNativeSignedComplexPotential432 cut center h
      (fun e c=>actualOldNativePeriodicWave432 m e.1*u e.2 c) e c=
      actualOldNativePeriodicWave432 m (rawTopOrdinarySignedNativeSite432 N cut center h
        (rawTopOrdinaryNativeOfCoord432 N 0))*
      actualOldNativePeriodicWave432 (rawTopNativeSignedMesh432 h m) e.1*
      (actualOldC1Signed432 (rawTopNativeSignedCochain432 h) p*ᵥ(fun j=>u j c)) e.2:=by
  intro p
  let σ:=rawTopNativeSignedCochain432 h
  have he:(actualOldC1Signed432 σ p*ᵥ(fun j=>u j c)) e.2=
      actualHistAxisPhase432 σ p (h.1 e.2)*u (h.1 e.2) c:=by
    unfold Matrix.mulVec dotProduct
    simp_rw [actualOldC1SignedEntry432]
    have hEq(j:Fin 4):e.2=σ.1 j↔j=h.1 e.2:=by
      unfold σ rawTopNativeSignedCochain432
      change e.2=h.1.symm j↔_
      constructor
      · intro hj;rw [hj,Equiv.apply_symm_apply]
      · intro hj;rw [hj,Equiv.symm_apply_apply]
    simp_rw [hEq,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [he]
  unfold rawTopNativeSignedComplexPotential432 actualHistAxisPhase432 histAxisSign
  have hflip:σ.2 (h.1 e.2)=!(h.2 e.2):=by simp [σ,rawTopNativeSignedCochain432]
  rw [hflip]
  by_cases hb:h.2 e.2
  · simp [hb]
    rw [rawTopNativeSignedWaveRead432 cut center h m e.1]
    simp
  · simp [hb]
    rw [rawTopNativeWaveRetreat432,rawTopNativeSignedWaveRead432 cut center h m e.1]
    dsimp [p]
    ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedComplexPotentialWave432
