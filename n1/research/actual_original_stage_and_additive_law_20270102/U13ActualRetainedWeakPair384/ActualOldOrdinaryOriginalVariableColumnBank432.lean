import ActualOldOrdinaryOriginalDirectEndBank432
import ActualOldOrdinaryOriginalFlatPathScalar432
import ActualOldOrdinaryOriginalCutAPSeam432
import ActualFirstVariableBox432
import ActualOldNativeRawLocalTreePrefix432
/-! Original variable smooth column occurrence reconstructed from
literal ActualFirstVariableBox offset/scalar/path choice (all 24
orders), with historical actualSmoothColorColumnBank endpoint,
AP/adjoint/read/weight conventions. No claim of byte identity
with unavailable ActualFirstVariableSameXBank432. Same one-grid
ordinary stride; no doubled substitution. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativePathEdit948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
set_option maxHeartbeats 1500000

def actualOldOrdinaryOriginalVariableColumnRoute432(L m:ℕ)(p:ActualFirstVariablePathChoice L m):List Step:=
  actualOrderedLiftRoute p.2 (actualFirstVariableOffset L m p.1)

def actualOldOrdinaryOriginalVariableColumnBank432{Read:Type}(N M L m:ℕ)
    (Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N)
      (ActualOldOrdinaryOriginalNativeSpin432 M) Read where
  Path _ _:=ActualFirstVariablePathChoice L m
  coeff x y p:=
    let route:=actualOldOrdinaryOriginalVariableColumnRoute432 L m p
    if actualOldOrdinaryOriginalRouteEnd432 N x.1 route=actualOldOrdinaryOriginalSmoothRoot432 N M L y.1 ∧ x.2=y.2 then
      (actualFirstVariableColumnScalar L m*actualOldOrdinaryOriginalPathAP432 N cut x.1 route)•
        adMatrix (actualOldOrdinaryOriginalPathTransport432 N Vcolumn x.1 route)
    else 0
  lift _ _ p:=actualFirstVariableOffset L m p.1
  reads x _ p:=(actualOldOrdinaryOriginalReadList432 N x.1
    (actualOldOrdinaryOriginalVariableColumnRoute432 L m p)).flatMap readF
  weight _ _ p:=Real.exp (a*(actualOldOrdinaryOriginalVariableColumnRoute432 L m p).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

theorem actualOldOrdinaryOriginalVariableColumnLift432 (L m:ℕ)(p:ActualFirstVariablePathChoice L m)(i:Fin 4):
    signedNet (actualOldOrdinaryOriginalVariableColumnRoute432 L m p) i=
      actualFirstVariableOffset L m p.1 i:=actualOrderedLiftNet _ _ _

theorem actualOldOrdinaryOriginalVariableColumnFlat432{Read:Type}(N M L m:ℕ)
    (cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    actualOldOrdinaryOriginalFlatPathScalar432
      (actualOldOrdinaryOriginalVariableColumnBank432 N M L m (fun _=>1) cut readF a):=by
  intro i j p
  unfold actualOldOrdinaryOriginalVariableColumnBank432
  dsimp only []
  split
  · rw [actualOldOrdinaryOriginalFlatPathTransport432,adjoint_one]
    exact ⟨_,rfl⟩
  · exact ⟨0,by simp⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalVariableColumnLift432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalVariableColumnFlat432
