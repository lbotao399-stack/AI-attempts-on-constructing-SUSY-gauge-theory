import ActualOldNativeFlatJCurvatureMode432
import ActualOldUncutPhysicalFineLinearCellCoreUnified432
import ActualOldUncutPhysicalNoiseLinearPairCoreUnified432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeFineCurvatureModes432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hNM:N.val=step.L*M.val)(hodd:step.L%2=1)
    (hell:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot)))
    (A:Site N.val→Fin 4×Fin 3→ℂ)(f:FC (RegisteredFace N.val)):
    actualOldNativeFlatJCurvature432 (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot
      (actualOldNativeComplexCurl432 A) f=
      ∑a:HistAlias M.val,∑l:HistAlias step.L,actualOldFineLinearAliasRow432 (N:=N) steps step row a l
        (actualOldNativeFinePotentialAmp432 step.L step.hL hNM A a l) f:=by
  let S:=actualOldDiagonalHistory432 steps
  let V:=actualOldNativeFinePotentialAmp432 step.L step.hL hNM A
  let m:=fun (a:HistAlias M.val)(l:HistAlias step.L)=>
    actualOldFineAliasIndex432 (M:=M) step.L (actualPhysicalCenteredMeshIndex432 M a) l
  have hA:A=fun x i=>∑a:HistAlias M.val,∑l:HistAlias step.L,actualOldNativePeriodicWave432 (m a l) x*V a l i:=by
    funext x i;exact actualOldNativeFinePotentialModeExpansion432 step.L step.hL hNM hodd A x i
  nth_rw 1 [hA]
  have hc:actualOldNativeComplexCurl432 (N:=N) (fun x i=>∑a:HistAlias M.val,∑l:HistAlias step.L,
      actualOldNativePeriodicWave432 (m a l) x*V a l i)=
      fun f=>∑a:HistAlias M.val,∑l:HistAlias step.L,
        actualOldNativeComplexCurl432 (N:=N) (fun x i=>actualOldNativePeriodicWave432 (m a l) x*V a l i) f:=by
    funext f
    rw [actualOldNativeCurlFiniteSum432 (N:=N) (fun a x i=>∑l:HistAlias step.L,actualOldNativePeriodicWave432 (m a l) x*V a l i)]
    apply Finset.sum_congr rfl
    intro a _
    exact actualOldNativeCurlFiniteSum432 (N:=N) (fun l x i=>actualOldNativePeriodicWave432 (m a l) x*V a l i) f
  rw [hc,actualOldNativeFlatJCurvatureFiniteSum432 S row.σfine row.cdfine row.fineRoot
    (fun a f=>∑l:HistAlias step.L,actualOldNativeComplexCurl432 (N:=N) (fun x i=>actualOldNativePeriodicWave432 (m a l) x*V a l i) f)]
  apply Finset.sum_congr rfl
  intro a _
  rw [actualOldNativeFlatJCurvatureFiniteSum432 S row.σfine row.cdfine row.fineRoot
    (fun l f=>actualOldNativeComplexCurl432 (N:=N) (fun x i=>actualOldNativePeriodicWave432 (m a l) x*V a l i) f)]
  apply Finset.sum_congr rfl
  intro l _
  have hm:actualPhysicalMeshMomentum432 N (m a l)∈physicalMomentumBox:=by
    rw [show m a l=actualPhysicalCenteredMeshIndex432 N (actualOldNativeFineModeIndexEquiv432 step.L step.hL hNM (a,l)) from
      (actualOldNativeFineModeIndex432 step.L step.hL hNM hodd a l).symm]
    exact actualPhysicalCenteredMeshInBox432 N _
  have hmp:(fun i=>(actualPhysicalMeshMomentum432 N (m a l) i:ℂ))=
      histAliasMomentum step.L (actualOldMeshP432 a) l:=by
    funext i;exact actualOldFineAliasMomentum432 step.L step.hL hNM _ l i
  simp_rw [actualOldNativePhysicalCurlWave432]
  erw [actualOldNativeFlatJCurvatureOneWave432 S row.σfine row.cdfine row.fineRoot hell _ hm
    (fun q=>((histD1 (fun i=>(actualPhysicalMeshMomentum432 N (m a l) i:ℂ)))*ᵥ(fun j=>V a l (j,q.2))) q.1) f]
  rw [hmp]
  unfold actualOldFineLinearAliasRow432 actualOldFineJAmplitude432
  change actualOldNativePeriodicWave432 (m a l) f.1.1*
      (∑I:HistTwo,actualJSymbol S row.σfine row.cdfine row.fineRoot
        (histAliasMomentum step.L (actualOldMeshP432 a) l) (registeredDoubledFace f.1.2 f.2.1) I*
        ((histD1 (histAliasMomentum step.L (actualOldMeshP432 a) l))*ᵥ(fun j=>V a l (j,f.2.2))) I)=_
  congr 1
  exact congrFun (Matrix.mulVec_mulVec (fun j=>V a l (j,f.2.2))
    (actualJSymbol S row.σfine row.cdfine row.fineRoot (histAliasMomentum step.L (actualOldMeshP432 a) l))
    (histD1 (histAliasMomentum step.L (actualOldMeshP432 a) l))) (registeredDoubledFace f.1.2 f.2.1)
theorem actualOldNativeCoarseCurvatureModes432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hell:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualEllSymbol (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step)
        row.σout row.cdout row.outRoot)))
    (B0:Site M.val→Fin 4×Fin 3→ℂ)(f:CC (RegisteredFace M.val)):
    actualOldNativeFlatJCurvature432 (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step)
      row.σout row.cdout row.outRoot (actualOldNativeComplexCurl432 B0) f=
      ∑a:HistAlias M.val,actualOldCoarseLinearJMode432 steps step row a (actualOldNativeCoarsePotentialAmp432 B0 a) f:=by
  let V:=actualOldNativeCoarsePotentialAmp432 B0
  let O:=actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step
  have hA:B0=fun x i=>∑a:HistAlias M.val,actualOldNativeDFT432 M a x*V a i:=by
    funext x i;exact actualOldNativeCoarsePotentialModeExpansion432 B0 x i
  nth_rw 1 [hA]
  have hc:actualOldNativeComplexCurl432 (N:=M) (fun x i=>∑a:HistAlias M.val,actualOldNativeDFT432 M a x*V a i)=
      fun f=>∑a:HistAlias M.val,actualOldNativeComplexCurl432 (N:=M) (fun x i=>actualOldNativeDFT432 M a x*V a i) f:=by
    funext f
    exact actualOldNativeCurlFiniteSum432 (N:=M) (fun a x i=>actualOldNativeDFT432 M a x*V a i) f
  rw [hc,actualOldNativeFlatJCurvatureFiniteSum432 O row.σout row.cdout row.outRoot
    (fun a f=>actualOldNativeComplexCurl432 (N:=M) (fun x i=>actualOldNativeDFT432 M a x*V a i) f)]
  apply Finset.sum_congr rfl
  intro a _
  unfold actualOldNativeDFT432
  simp_rw [actualOldNativePhysicalCurlWave432]
  erw [actualOldNativeFlatJCurvatureOneWave432 O row.σout row.cdout row.outRoot hell _
    (actualPhysicalCenteredMeshInBox432 M a)
    (fun q=>((histD1 (fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)))*ᵥ(fun j=>V a (j,q.2))) q.1) f]
  unfold actualOldCoarseLinearJMode432 actualOldCoarseJAmplitude432 actualOldNativeDFT432
  congr 1
  exact congrFun (Matrix.mulVec_mulVec (fun j=>V a (j,f.2.2))
    (actualJSymbol O row.σout row.cdout row.outRoot (actualOldMeshP432 a))
    (histD1 (actualOldMeshP432 a))) (registeredDoubledFace f.1.2 f.2.1)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineCurvatureModes432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseCurvatureModes432
