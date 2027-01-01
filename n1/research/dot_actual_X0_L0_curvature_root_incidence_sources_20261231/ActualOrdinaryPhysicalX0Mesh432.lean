import ActualOrdinaryPhysicalPathMeshLaurent432
import ActualOrdinaryPhysicalCoarseNoiseMesh432

/-! Actual unrooted complete pair X0 Laurent row on chosen
original stationary rectangle and actual ordered samples.
Preliminary root response cancels by actual X0 source. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualOrdinaryComplexPairAverage432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:actualPhysicalComplexPotential432 N)(y:Paper.Lattice M)(i:I)(c:Fin 3):ℂ:=
  (1/((Fintype.card I:ℂ)*(Fintype.card FrameOrder:ℂ)))*
  ∑u:I,∑π:FrameOrder,
    actualComplexPhysicalPathRead432 A c
      (actualStationaryNativeCenterEquiv N step.L cutF ((data.patch y).site i))
      ((data.patch y).pair i u π)

def actualOrdinaryComplexPairMean432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:actualPhysicalComplexPotential432 N)(y:Paper.Lattice M)(c:Fin 3):ℂ:=
  (1/(step.L:ℂ)^(4*step.J))*
    ∑d:ActualFirstVariableOffsetChoice step.L step.J,
      actualOrdinaryComplexPairAverage432 step data cutF A y (actualOrdinaryJointSample432 step data y d) c

def actualOrdinaryComplexPairX432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (A:actualPhysicalComplexPotential432 N)(χ:ActualPhysicalComplexCoarseFrame432 M):
    Paper.Lattice N×Fin 3→ℂ:=
  fun e=>let y:=actualOrdinaryJointParent432 step e.1
    -χ (y,e.2)+
      actualOrdinaryComplexPairAverage432 step data cutF A y (read.member e.1) e.2-
      actualOrdinaryComplexPairMean432 step data cutF A y e.2

theorem actualOrdinaryComplexPairXReal432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (v:ActualJointTangent432 N M→ℝ)(e:ActualJointGaugeSite432 N):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryComplexPairX432 step data cutF read (fun a=>(v (.inl a):ℂ)) (fun a=>(v (.inr a):ℂ)) e=
      (actualOrdinaryJointXAction432 step data cutF read v e:ℂ):=by
  dsimp only
  rw [actualOrdinaryJointPairXFromActual432 step hNM cutC cutF lift r0 σ hcover hroot read]
  unfold actualOrdinaryComplexPairX432 actualOrdinaryJointPairX432
    actualOrdinaryComplexPairAverage432 actualOrdinaryJointPairAverage432
    actualOrdinaryComplexPairMean432 actualOrdinaryJointPairMean432
  simp_rw [actualComplexPhysicalPathRealRead432]
  push_cast
  rfl

def actualPhysicalPairLaurent432 (lift:I→LiftVector)(p:HistMomentum)(v:Fin 4→ℂ)(i:I):ℂ:=
  (1/((Fintype.card I:ℂ)*(Fintype.card FrameOrder:ℂ)))*
    ∑u:I,∑π:FrameOrder,
      Complex.exp (Complex.I*∑j:Fin 4,p j*(lift i j:ℂ))*
        actualPhysicalRouteWaveCoeff432 p v (actualOrderedLiftRoute π (lift u-lift i))

theorem actualOrdinaryPatchSiteLift432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (y:Paper.Lattice M)(i:I):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualStationaryNativeCenterEquiv N step.L cutF ((data.patch y).site i)=
      actualOrdinaryPeriodicLift (actualSmoothRoot step.L y) (lift i):=by
  dsimp [actualOrdinaryPredictorDataFromPatches,actualOrderedFrameTable]
  rw [actualStationaryNativeCenter_route,actualPhysicalCanonicalEndCover432,
    actualOrdinaryNativeRootCentered432]
  rfl

theorem actualOrdinaryComplexPairAverageMesh432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (m:LiftVector)(v:Fin 4×Fin 3→ℂ)(y:Paper.Lattice M)(i:I)(c:Fin 3):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryComplexPairAverage432 step data cutF
      (fun e=>actualPhysicalCenteredMeshWave432 N m (((step.L-1)/2:ℕ):ℤ) e.1.1*
        v (e.1.2,e.2)) y i c=
      actualPhysicalCenteredMeshWave432 M m 0 y*
        actualPhysicalPairLaurent432 lift (fun j=>(actualPhysicalMeshMomentum432 N m j:ℂ))
          (fun j=>v (j,c)) i:=by
  dsimp only
  unfold actualOrdinaryComplexPairAverage432 actualPhysicalPairLaurent432
  simp_rw [actualPhysicalPathMeshRead432,actualOrdinaryPatchSiteLift432 step hNM cutC cutF lift r0 σ hcover,
    actualPhysicalCenteredMeshWaveShift432,actualPhysicalMeshRootPhase432 step.L step.hL hNM]
  unfold dotLift
  push_cast
  simp_rw [mul_assoc,←Finset.mul_sum]
  dsimp [actualOrdinaryPredictorDataFromPatches,actualOrderedFrameTable]
  ring

def actualPhysicalCenteredPairLaurent432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (lift:I→LiftVector)(p:HistMomentum)(v:Fin 4→ℂ)(y:Paper.Lattice M)(i:I):ℂ:=
  actualPhysicalPairLaurent432 lift p v i-
    (1/(step.L:ℂ)^(4*step.J))*
      ∑d:ActualFirstVariableOffsetChoice step.L step.J,
        actualPhysicalPairLaurent432 lift p v (actualOrdinaryJointSample432 step data y d)

theorem actualOrdinaryComplexPairXMesh432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (m:LiftVector)(v:Fin 4×Fin 3→ℂ)(χ:Fin 3→ℂ)(e:Paper.Lattice N×Fin 3):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    let y:=actualOrdinaryJointParent432 step e.1
    actualOrdinaryComplexPairX432 step data cutF read
      (fun e=>actualPhysicalCenteredMeshWave432 N m (((step.L-1)/2:ℕ):ℤ) e.1.1*v (e.1.2,e.2))
      (fun e=>actualPhysicalCenteredMeshWave432 M m 0 e.1*χ e.2) e=
      actualPhysicalCenteredMeshWave432 M m 0 y*
        (actualPhysicalCenteredPairLaurent432 step data lift
          (fun j=>(actualPhysicalMeshMomentum432 N m j:ℂ)) (fun j=>v (j,e.2)) y (read.member e.1)-χ e.2):=by
  dsimp only
  unfold actualOrdinaryComplexPairX432 actualOrdinaryComplexPairMean432 actualPhysicalCenteredPairLaurent432
  simp_rw [actualOrdinaryComplexPairAverageMesh432 step hNM cutC cutF lift r0 σ hcover]
  rw [←Finset.mul_sum]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryComplexPairXMesh432
