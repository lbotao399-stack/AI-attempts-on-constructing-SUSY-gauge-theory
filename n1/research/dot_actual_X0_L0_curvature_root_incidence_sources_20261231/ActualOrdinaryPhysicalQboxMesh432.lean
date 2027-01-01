import ActualOrdinaryPhysicalQ1Mesh432
import ActualOrdinaryA0FineAliasWave432

/-! Literal actual Qbox site row Fourier read on the same
ordered J-fold physical sample as actual centered Q1. No line
factor and no independently sampled point. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualOrdinaryComplexQbox432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(u:Paper.Lattice N×Fin 3→ℂ):
    Paper.Lattice M×Fin 3→ℂ:=
  fun e=>(1/(step.L:ℂ)^(4*step.J))*
    ∑d:ActualFirstVariableOffsetChoice step.L step.J,
      u (actualStationaryNativeCenterEquiv N step.L cutF
        ((data.patch e.1).site (actualOrdinaryJointSample432 step data e.1 d)),e.2)

theorem actualOrdinaryComplexQboxReal432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (u:ActualJointGaugeSite432 N→ℝ)(e:Paper.Lattice M×Fin 3):
    actualOrdinaryComplexQbox432 step data cutF (fun a=>(u a:ℂ)) e=
      (actualOrdinaryJointQbox432 step data cutF read u e:ℂ):=by
  unfold actualOrdinaryComplexQbox432 actualOrdinaryJointQbox432
  push_cast
  rfl

theorem actualOrdinaryJointSamplePhysicalLift432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (y:Paper.Lattice M)(d:ActualFirstVariableOffsetChoice step.L step.J):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualStationaryNativeCenterEquiv N step.L cutF
      ((data.patch y).site (actualOrdinaryJointSample432 step data y d))=
      actualOrdinaryPeriodicLift (actualSmoothRoot step.L y)
        (actualFirstVariableOffset step.L step.J d):=by
  exact actualOrdinaryConnectorStartLift432 step hNM cutC cutF lift r0 σ hcover (y,0) d

theorem actualOrdinaryComplexQboxMesh432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (m:LiftVector)(u:Fin 3→ℂ)(e:Paper.Lattice M×Fin 3):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryComplexQbox432 step data cutF
      (fun a=>actualPhysicalCenteredMeshWave432 N m (((step.L-1)/2:ℕ):ℤ) a.1*u a.2) e=
      actualPhysicalCenteredMeshWave432 M m 0 e.1*
        histBox step.L (fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ))^step.J*u e.2:=by
  dsimp only
  let p:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
  unfold actualOrdinaryComplexQbox432
  simp_rw [actualOrdinaryJointSamplePhysicalLift432 step hNM cutC cutF lift r0 σ hcover,
    actualPhysicalCenteredMeshWaveShift432,actualPhysicalMeshRootPhase432 step.L step.hL hNM]
  unfold dotLift
  push_cast
  simp_rw [←Finset.sum_mul,←Finset.mul_sum]
  have hMean:=actualPhysicalOrderedBoxMean432 step.L step.J step.hL p
  change (1/(step.L:ℂ)^(4*step.J))*
    (actualPhysicalCenteredMeshWave432 M m 0 e.1*
      (∑d:ActualFirstVariableOffsetChoice step.L step.J,
        Complex.exp (Complex.I*∑i:Fin 4,p i*(actualFirstVariableOffset step.L step.J d i:ℂ)))*u e.2)=_
  linear_combination (actualPhysicalCenteredMeshWave432 M m 0 e.1*u e.2)*hMean

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryComplexQboxMesh432
