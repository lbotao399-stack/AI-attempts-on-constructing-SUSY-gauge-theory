import ActualOldOrdinaryHistorySignFourier432
import ActualOldOrdinaryOriginalVariableColumnBank432
import ActualOldNativePatchAllRouteLength432
/-! Literal original variable history regular sign transport
bank, historical ActualOccupiedCountableBandPhysicalBank432 and
ActualOccupiedRegularBandSymbolAndPath432 at12304d6b. Every true
signed cover d and ordered path retained once (24⁻¹); actual stride
weights coarse lengths in fine units, native SU2 color. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
set_option maxHeartbeats 1500000
abbrev ActualOldOrdinaryBandPath432:=LiftVector×Equiv.Perm (Fin 4)
def actualOldOrdinaryOriginalBandOrderedRoute432(p:ActualOldOrdinaryBandPath432):List Step:=
  actualOrderedLiftRoute p.2 p.1
def actualOldOrdinaryOriginalBandTransportBank432{Read:Type}(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 N) Read where
  Path _ _:=ActualOldOrdinaryBandPath432
  coeff x y p:=
    let route:=actualOldOrdinaryOriginalBandOrderedRoute432 p
    if actualOldOrdinaryOriginalRouteEnd432 N x.1 route=y.1 then
      (actualOldOrdinaryHistorySignFourier432 steps p.1 x.2 y.2/24*
        actualOldOrdinaryOriginalPathAP432 N cut x.1 route)•
        adMatrix (actualOldOrdinaryOriginalPathTransport432 N U x.1 route)
    else 0
  lift _ _ p:=fun μ=>(stride:ℤ)*p.1 μ
  reads x _ p:=(actualOldOrdinaryOriginalReadList432 N x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p)).flatMap readF
  weight _ _ p:=Real.exp (a*stride*(actualOldOrdinaryOriginalBandOrderedRoute432 p).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le
theorem actualOldOrdinaryOriginalBandOrderedLength432(p:ActualOldOrdinaryBandPath432):
    (actualOldOrdinaryOriginalBandOrderedRoute432 p).length=actualOrdinaryEllCoverLength432 p.1:=
  actualOldNativeOrderedLiftLength432 p.2 p.1
theorem actualOldOrdinaryOriginalBandOrderedEndpoint432(N:ℕ)(x:Fin 4→ZMod N)(p:ActualOldOrdinaryBandPath432)(i:Fin 4):
    actualOldOrdinaryOriginalRouteEnd432 N x (actualOldOrdinaryOriginalBandOrderedRoute432 p) i=
      x i+(p.1 i:ZMod N):=by
  rw [actualOldOrdinaryOriginalRouteNet432]
  congr 1
  exact congrArg (fun z:ℤ=>(z:ZMod N)) (actualOrderedLiftNet p.2 p.1 i)
theorem actualOldOrdinaryOriginalBandTransportFlat432{Read:Type}(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    actualOldOrdinaryOriginalFlatPathScalar432
      (actualOldOrdinaryOriginalBandTransportBank432 N steps (fun _=>1) cut readF stride a):=by
  intro i j p
  unfold actualOldOrdinaryOriginalBandTransportBank432
  dsimp only []
  split
  · rw [actualOldOrdinaryOriginalFlatPathTransport432,adjoint_one]
    exact ⟨_,rfl⟩
  · exact ⟨0,by simp⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandOrderedLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandOrderedEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTransportFlat432
