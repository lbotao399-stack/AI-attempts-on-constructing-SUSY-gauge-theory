import ActualOldNativeStraightDefinition432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualPhysicalFlatSymbolEntry851
set_option maxHeartbeats 250000
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeStraightLinearWave432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (a:HistAlias M.val)(l:HistAlias step.L)(V:Fin 4×Fin 3→ℂ)
    (y:Site M.val)(i:Fin 4)(c:Fin 3):
    actualOldNativeStraightLinear432 step hNM
      (fun x j=>actualOldNativePeriodicWave432
        (actualOldFineAliasIndex432 (M:=M) step.L (actualPhysicalCenteredMeshIndex432 M a) l) x*V j) y i c=
      actualOldNativeDFT432 M a y*(histFilter step.L step.J (histAliasMomentum step.L (fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)) l) i*V (i,c)):=by
  let m:=actualOldFineAliasIndex432 (M:=M) step.L (actualPhysicalCenteredMeshIndex432 M a) l
  let k:=histAliasMomentum step.L (fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)) l
  let x:=fineCenter step.L step.hL hNM y
  let P:=actualOldNativeDFT432 M a y
  have hmp:∀i:Fin 4,(actualPhysicalMeshMomentum432 N m i:ℂ)=k i:=
    actualOldFineAliasMomentum432 step.L step.hL hNM (actualPhysicalCenteredMeshIndex432 M a) l
  have hx:actualOldNativePeriodicWave432 m x=P:=
    actualOldNativeFineCenterAliasPhase432 step.L step.hL hNM a l y
  have hphase (d:ActualA0NativeOrderedDraw432 step.L step.J)(j:Fin step.L):
      actualOldNativePeriodicWave432 m (endSigned x
        (canonicalRoute (actualA0NativeOrderedDrawOffset432 step.L step.J d+Pi.single i (j.val:ℤ))))=
      P*Complex.exp (Complex.I*(∑u:Fin 4,k u*(actualA0NativeOrderedDrawOffset432 step.L step.J d u:ℂ)))*
        Complex.exp (Complex.I*(j.val:ℂ)*k i):=by
    rw [actualOldNativeWaveOffsetLinePhase432,hx]
    have hs:(∑u:Fin 4,(actualPhysicalMeshMomentum432 N m u:ℂ)*
        (actualA0NativeOrderedDrawOffset432 step.L step.J d u:ℂ))=
        ∑u:Fin 4,k u*(actualA0NativeOrderedDrawOffset432 step.L step.J d u:ℂ):=by
      apply Finset.sum_congr rfl
      intro u _
      rw [hmp u]
    rw [hs,hmp i]
  apply actualOldNativeStraightLinearRead432 step hNM _ y i c P (V (i,c)) k
  intro d j
  exact congrArg (fun z:ℂ=>z*V (i,c)) (hphase d j)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStraightLinearWave432
