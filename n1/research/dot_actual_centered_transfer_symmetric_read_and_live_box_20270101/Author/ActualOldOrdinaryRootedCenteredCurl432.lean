import ActualOrdinaryJointCenteredStraightFromActual432
import ActualOrdinaryPhysicalQ1Mesh432
import ActualOrdinaryPhysicalCurlMesh432
import ActualOldUncutCenteredPhysicalLinearRead432

/-! Original old rooted Q_r differs from the one actual centered
straight Q by the literal endpoint gradient, on the same original
full frame/predictor sample bank. No hard-two geometry or law
enters. The difference of true physical curls is exactly zero. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualOldCenteredGradient432(φ:Paper.Lattice M→Fin 3→ℝ):FirstStationaryPotential M:=
  fun e=>φ (e.1.1+Paper.unitStep e.1.2) e.2-φ e.1.1 e.2

theorem actualOldRootedStraightGradient432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (A:FirstStationaryPotential N):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryStationaryQ1 step data cutF A=
      actualOrdinaryJointStraightQ1_432 step data cutF A+
        actualOldCenteredGradient432 (actualOrdinaryJointCenter1_432 step data cutF read A):=by
  dsimp only
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  have h:=actualOrdinaryJointCenteredStraightFromActual432 step hNM cutC cutF lift r0 σ
    hcover read A
  funext e
  have he:=congrFun h e
  change actualOrdinaryJointCenteredQ1_432 step data cutF read A e=
      actualOrdinaryJointStraightQ1_432 step data cutF A e at he
  unfold actualOrdinaryJointCenteredQ1_432 at he
  simp only [Pi.add_apply,actualOldCenteredGradient432]
  linarith

theorem actualOldCenteredGradientCurlZero432
    (φ:Paper.Lattice M→Fin 3→ℝ)(e:Paper.Lattice M×HistTwo×Fin 3):
    actualOrdinaryComplexF1432 (fun a=>(actualOldCenteredGradient432 φ a:ℂ)) e=0:=by
  unfold actualOrdinaryComplexF1432 actualOldCenteredGradient432
  dsimp only
  push_cast
  rw [show e.1+Paper.unitStep (orderedFaceAxis e.2.1 0)+Paper.unitStep (orderedFaceAxis e.2.1 1)=
      e.1+Paper.unitStep (orderedFaceAxis e.2.1 1)+Paper.unitStep (orderedFaceAxis e.2.1 0) by abel]
  ring

theorem actualOldRootedStraightCurlEq432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (A:FirstStationaryPotential N)(e:Paper.Lattice M×HistTwo×Fin 3):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryComplexF1432 (fun a=>(actualOrdinaryStationaryQ1 step data cutF A a:ℂ)) e=
      actualOrdinaryComplexF1432 (actualOrdinaryComplexStraightQ1432 step data cutF
        (fun a=>(A a:ℂ))) e:=by
  dsimp only
  rw [actualOldRootedStraightGradient432 step hNM cutC cutF lift r0 σ hcover read A]
  simp_rw [actualOrdinaryComplexStraightQ1Real432]
  have h:=actualOldCenteredGradientCurlZero432
    (actualOrdinaryJointCenter1_432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF read A) e
  unfold actualOrdinaryComplexF1432 at *
  simp only [Pi.add_apply,Complex.ofReal_add] at *
  linear_combination h

end
end Step17Source.Occupied.Marked
