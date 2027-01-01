import Step05ActualNativeSignedPotentialWave432
import Step05ActualNativeOldJCurvatureGram432
import ActualOldNativeEllFourierReceipt432
import ActualOldNativeFlatJCurvatureMode432

/-! The actual old signed native fine J row on each genuine physical
wave. Signed affine cut phase remains the actual transformed site,
and the negative stored-link predecessor is the actual C1 phase. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def rawTopNativeSignedJPhysicalRow432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (A:Link N.val→Fin 3→ℂ)(e:Site N.val×HistTwo×Fin 3)(t:Fin 2):ℂ:=
  actualOldNativeFlatJCurvature432 (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot
    (actualOldNativeComplexCurl432 (fun x j=>rawTopNativeSignedComplexPotential432 cut center h A (x,j.1) j.2))
    ((e.1,e.2.1),t,e.2.2)

theorem rawTopNativeSignedMeshInPhysicalBox432(h:RawTopOrdinarySignedChannel432)(m:LiftVector)
    (hm:actualPhysicalMeshMomentum432 N m∈physicalMomentumBox):
    actualPhysicalMeshMomentum432 N (rawTopNativeSignedMesh432 h m)∈physicalMomentumBox:=by
  intro i
  have hq:=hm (h.1 i)
  unfold actualPhysicalMeshMomentum432 rawTopNativeSignedMesh432 at *
  by_cases hb:h.2 i
  · simpa [hb] using hq
  · simp [hb,Int.cast_neg,mul_neg,neg_div]
    constructor <;> linarith [hq.1,hq.2]

theorem rawTopNativeSignedJPhysicalMode432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (m:LiftVector)(hm:actualPhysicalMeshMomentum432 N m∈physicalMomentumBox)
    (u:Fin 4→Fin 3→ℂ)(e:Site N.val×HistTwo×Fin 3)(t:Fin 2):
    let p:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
    let q:=histSignedMomentum (rawTopNativeSignedCochain432 h) p
    let C:=actualOldC1Signed432 (rawTopNativeSignedCochain432 h) p
    let P:=actualJSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot q*
      histD1 q*C
    rawTopNativeSignedJPhysicalRow432 steps row cut center h
      (fun e c=>actualOldNativePeriodicWave432 m e.1*u e.2 c) e t=
      actualOldNativePeriodicWave432 m (rawTopOrdinarySignedNativeSite432 N cut center h e.1)*
       (P*ᵥ(fun j=>u j e.2.2)) (registeredDoubledFace e.2.1 t):=by
  intro p q C P
  let n:=rawTopNativeSignedMesh432 h m
  let phase:=actualOldNativePeriodicWave432 m
    (rawTopOrdinarySignedNativeSite432 N cut center h (rawTopOrdinaryNativeOfCoord432 N 0))
  let V:=fun (j:Fin 4×Fin 3)=>phase*(C*ᵥ(fun i=>u i j.2)) j.1
  have hq:(fun i=>(actualPhysicalMeshMomentum432 N n i:ℂ))=q:=
    rawTopNativeSignedMeshMomentum432 h m
  have hbox:=rawTopNativeSignedMeshInPhysicalBox432 h m hm
  have hv:(fun x j=>rawTopNativeSignedComplexPotential432 cut center h
      (fun e c=>actualOldNativePeriodicWave432 m e.1*u e.2 c) (x,j.1) j.2)=
      fun x j=>actualOldNativePeriodicWave432 n x*V j:=by
    funext x j
    rw [rawTopNativeSignedComplexPotentialWave432]
    change phase*actualOldNativePeriodicWave432 n x*(C*ᵥ(fun i=>u i j.2)) j.1=_
    dsimp [V]
    ring
  unfold rawTopNativeSignedJPhysicalRow432
  rw [hv]
  have hCurl:actualOldNativeComplexCurl432 (N:=N) (fun x j=>actualOldNativePeriodicWave432 n x*V j)=
      fun (f:RegisteredFace N.val×Fin 3)=>actualOldNativePeriodicWave432 n f.1.1*
        (histD1 (fun i=>(actualPhysicalMeshMomentum432 N n i:ℂ))*ᵥ(fun j=>V (j,f.2))) f.1.2:=by
    funext f
    exact actualOldNativePhysicalCurlWave432 n V f
  rw [hCurl]
  erw [actualOldNativeFlatJCurvatureOneWave432 (actualOldDiagonalHistory432 steps)
    row.σfine row.cdfine row.fineRoot
    (actualOldNativeEllFourierReceipt432 J steps hA hJ κmin hmin hκ row hRow) n hbox
    (fun f=> (histD1 (fun i=>(actualPhysicalMeshMomentum432 N n i:ℂ))*ᵥ(fun j=>V (j,f.2))) f.1) ((e.1,e.2.1),t,e.2.2)]
  rw [hq,rawTopNativeSignedWaveRead432]
  change actualOldNativePeriodicWave432 n e.1*
      (actualJSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot q*ᵥ
        (histD1 q*ᵥ(fun i=>V (i,e.2.2)))) (registeredDoubledFace e.2.1 t)=_
  have hV:(fun i=>V (i,e.2.2))=phase • (C*ᵥ(fun i=>u i e.2.2)):=rfl
  rw [hV,Matrix.mulVec_smul,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  try simp only [←Matrix.mul_assoc]
  change actualOldNativePeriodicWave432 n e.1*(phase*(P*ᵥ(fun i=>u i e.2.2)) (registeredDoubledFace e.2.1 t))=
    phase*actualOldNativePeriodicWave432 n e.1*(P*ᵥ(fun i=>u i e.2.2)) (registeredDoubledFace e.2.1 t)
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedJPhysicalMode432
