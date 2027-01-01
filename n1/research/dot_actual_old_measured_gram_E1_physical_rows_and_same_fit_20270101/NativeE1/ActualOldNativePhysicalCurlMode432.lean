import ActualOldNativePotentialModes432
import ActualOldNativeWaveEndpointCore432
import ActualHistoryExteriorD2D1432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
def actualOldNativeComplexCurl432(A:Site N.val→Fin 4×Fin 3→ℂ)
    (f:RegisteredFace N.val×Fin 3):ℂ:=
  let i:=orderedFaceAxis f.1.2 0
  let j:=orderedFaceAxis f.1.2 1
  let x:=f.1.1
  A x (i,f.2)+A (advance x i) (j,f.2)-A (advance x j) (i,f.2)-A x (j,f.2)
theorem actualOldNativeWaveAdvance432(m:LiftVector)(x:Site N.val)(i:Fin 4):
    actualOldNativePeriodicWave432 m (advance x i)=actualOldNativePeriodicWave432 m x*
      Complex.exp (Complex.I*(actualPhysicalMeshMomentum432 N m i:ℂ)):=by
  let z:LiftVector:=Pi.single i 1
  have h:toNativeSite (advance x i)=actualOldNativePeriodicLift432 (toNativeSite x) z:=by
    funext j
    change actualOldNativeCoord432 (advance x i) j=_
    rw [actualOldNativeCoordAdvance432]
    by_cases he:i=j
    · subst j;simp [z,actualOldNativePeriodicLift432];rfl
    · simp [z,actualOldNativePeriodicLift432,Pi.single_eq_of_ne he,he];rfl
  unfold actualOldNativePeriodicWave432
  rw [h,actualPhysicalCenteredMeshWaveShift432]
  have hz:dotLift (actualPhysicalMeshMomentum432 N m) z=actualPhysicalMeshMomentum432 N m i:=by
    unfold dotLift z
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb;simp [Pi.single_eq_of_ne hb]
    · simp
  rw [hz]
set_option maxHeartbeats 1000000 in
theorem actualOldD1SortedFaceCoeff432(I:HistTwo)(j a:Fin 4):
    actualHistD1Coeff432 I j a=
      if a=orderedFaceAxis I 0∧j=orderedFaceAxis I 1 then 1
      else if a=orderedFaceAxis I 1∧j=orderedFaceAxis I 0 then -1 else 0:=by
  revert I j a
  decide
theorem actualOldD1SortedFaceAction432 (p:HistMomentum)(I:HistTwo)(v:Fin 4→ℂ):
    (histD1 p*ᵥv) I=
      histQ p (orderedFaceAxis I 0)*v (orderedFaceAxis I 1)-
      histQ p (orderedFaceAxis I 1)*v (orderedFaceAxis I 0):=by
  unfold Matrix.mulVec dotProduct
  simp_rw [actualHistD1CoeffRead432,actualOldD1SortedFaceCoeff432]
  have hi:orderedFaceAxis I 0≠orderedFaceAxis I 1:=by revert I;decide
  simp only [Int.cast_ite,Int.cast_one,Int.cast_neg,Int.cast_zero,ite_mul,one_mul,zero_mul]
  have h(j:Fin 4):(∑a:Fin 4,if a=orderedFaceAxis I 0∧j=orderedFaceAxis I 1 then histQ p a else
      if a=orderedFaceAxis I 1∧j=orderedFaceAxis I 0 then -1*histQ p a else 0)=
      (if j=orderedFaceAxis I 1 then histQ p (orderedFaceAxis I 0) else 0)-
      (if j=orderedFaceAxis I 0 then histQ p (orderedFaceAxis I 1) else 0):=by
    by_cases hj:j=orderedFaceAxis I 1 <;> by_cases hk:j=orderedFaceAxis I 0
    · exact (hi (hk.symm.trans hj)).elim
    · simp [hj,hk,hi,Ne.symm hi]
    · simp [hj,hk,hi,Ne.symm hi]
    · simp [hj,hk,hi,Ne.symm hi]
  simp_rw [h,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem actualOldNativePhysicalCurlWave432(m:LiftVector)(v:Fin 4×Fin 3→ℂ)
    (f:RegisteredFace N.val×Fin 3):
    actualOldNativeComplexCurl432 (fun x i=>actualOldNativePeriodicWave432 m x*v i) f=
      actualOldNativePeriodicWave432 m f.1.1*
        (histD1 (fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ))*ᵥ(fun j=>v (j,f.2))) f.1.2:=by
  unfold actualOldNativeComplexCurl432
  simp only [actualOldNativeWaveAdvance432,actualOldD1SortedFaceAction432,histQ]
  ring
theorem actualOldNativeCurlFiniteSum432{I:Type}[Fintype I]
    (A:I→Site N.val→Fin 4×Fin 3→ℂ)(f:RegisteredFace N.val×Fin 3):
    actualOldNativeComplexCurl432 (fun x i=>∑a:I,A a x i) f=
      ∑a:I,actualOldNativeComplexCurl432 (A a) f:=by
  unfold actualOldNativeComplexCurl432
  simp [Finset.sum_add_distrib,Finset.sum_sub_distrib]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalCurlWave432
