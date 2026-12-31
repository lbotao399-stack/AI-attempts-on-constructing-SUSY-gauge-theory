import ActualOrdinaryPhysicalQ1Mesh432
import ActualOrdinaryA0FullPhysicalDecomposition432

/-! Actual one coarse centered weak-noise row. Physical straight
Q1 is the literal centered derivative from the actual common
patch constructor. The coarse frame term has sign −d0 χ and
prescribed B is subtracted only in the stationary residual. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

abbrev ActualPhysicalComplexCoarseFrame432 (M:ℕ+):Type:=Paper.Lattice M×Fin 3→ℂ

def actualOrdinaryComplexZ1432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)(cutF:Paper.Lattice N)
    (A:actualPhysicalComplexPotential432 N)(χ:ActualPhysicalComplexCoarseFrame432 M):
    actualPhysicalComplexPotential432 M:=
  fun e=>actualOrdinaryComplexStraightQ1432 step data cutF A e+
    χ (e.1.1,e.2)-χ (e.1.1+Paper.unitStep e.1.2,e.2)

theorem actualOrdinaryComplexZ1Real432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (v:ActualJointTangent432 N M→ℝ)(e:ActualStationaryLink M×Fin 3):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryComplexZ1432 step data cutF
      (fun a=>(v (.inl a):ℂ)) (fun b=>(v (.inr b):ℂ)) e=
      (actualOrdinaryJointZ1_432 step data cutF read v e:ℂ):=by
  dsimp only
  unfold actualOrdinaryComplexZ1432 actualOrdinaryJointZ1_432
  rw [actualOrdinaryComplexStraightQ1Real432]
  rw [actualOrdinaryJointCenteredStraightFromActual432 step hNM cutC cutF lift r0 σ hcover read]
  push_cast
  rfl

theorem actualOrdinaryComplexStraightQ1FiniteSum432 {K:Type}[Fintype K]
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:K→actualPhysicalComplexPotential432 N)
    (e:ActualStationaryLink M×Fin 3):
    actualOrdinaryComplexStraightQ1432 step data cutF (fun x=>∑j:K,A j x) e=
      ∑j:K,actualOrdinaryComplexStraightQ1432 step data cutF (A j) e:=by
  unfold actualOrdinaryComplexStraightQ1432
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]

def actualPhysicalCoarseWave432 (M:ℕ+)(a:HistAlias M.val)(y:Paper.Lattice M):ℂ:=
  actualPhysicalCenteredMeshWave432 M (actualPhysicalCenteredMeshIndex432 M a) 0 y

def actualPhysicalFineModeSum432 (step:ActualOrdinaryHistoryStep)
    (U:HistAlias M.val→HistAlias step.L→Fin 4×Fin 3→ℂ):actualPhysicalComplexPotential432 N:=
  fun e=>∑a:HistAlias M.val,∑l:HistAlias step.L,actualA0AllFineWave432 step a l e.1.1*
    U a l (e.1.2,e.2)

def actualPhysicalCoarseFrameModeSum432
    (X:HistAlias M.val→Fin 3→ℂ):ActualPhysicalComplexCoarseFrame432 M:=
  fun e=>∑a:HistAlias M.val,actualPhysicalCoarseWave432 M a e.1*X a e.2

def actualPhysicalCoarsePotentialModeSum432
    (B:HistAlias M.val→Fin 4×Fin 3→ℂ):actualPhysicalComplexPotential432 M:=
  fun e=>∑a:HistAlias M.val,actualPhysicalCoarseWave432 M a e.1.1*B a (e.1.2,e.2)

def actualPhysicalCoarseResidualAmplitude432 (step:ActualOrdinaryHistoryStep)
    (U:HistAlias M.val→HistAlias step.L→Fin 4×Fin 3→ℂ)
    (X:HistAlias M.val→Fin 3→ℂ)(a:HistAlias M.val)(i:Fin 4)(c:Fin 3):ℂ:=
  let p:=fun j=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) j:ℂ)
  (∑l:HistAlias step.L,histFilter step.L step.J (histAliasMomentum step.L p l) i*
    U a l (i,c))-histQ p i*X a c

theorem actualPhysicalFineComplexMomentumAlias432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(m:LiftVector)(l:HistAlias step.L):
    (fun i=>(actualPhysicalMeshMomentum432 N (actualA0FineMeshIndex432 M step m l) i:ℂ))=
      histAliasMomentum step.L (fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)) l:=by
  rw [actualA0FineMeshMomentumAlias432 step hNM]
  funext i
  unfold physicalAliasMomentum histAliasMomentum
  push_cast
  rfl

theorem actualOrdinaryComplexZ1ModeSum432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (U:HistAlias M.val→HistAlias step.L→Fin 4×Fin 3→ℂ)
    (X:HistAlias M.val→Fin 3→ℂ)(e:ActualStationaryLink M×Fin 3):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryComplexZ1432 step data cutF (actualPhysicalFineModeSum432 step U)
      (actualPhysicalCoarseFrameModeSum432 X) e=
      ∑a:HistAlias M.val,actualPhysicalCoarseWave432 M a e.1.1*
        actualPhysicalCoarseResidualAmplitude432 step U X a e.1.2 e.2:=by
  dsimp only
  unfold actualOrdinaryComplexZ1432 actualPhysicalFineModeSum432 actualPhysicalCoarseFrameModeSum432
    actualPhysicalCoarseWave432 actualA0AllFineWave432
  simp_rw [actualOrdinaryComplexStraightQ1FiniteSum432]
  simp_rw [actualOrdinaryComplexStraightQ1Mesh432 step hNM cutC cutF lift r0 σ hcover,
    actualA0CoarseAliasWave432,actualPhysicalFineComplexMomentumAlias432 step hNM]
  simp_rw [actualPhysicalMeshPositiveStep432]
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [show ∀(w:ℂ)(f:HistAlias step.L→ℂ),∑l:HistAlias step.L,w*f l=w*∑l:HistAlias step.L,f l
      from fun w f=>(Finset.mul_sum _ _ _).symm]
  unfold actualPhysicalCoarseResidualAmplitude432 actualPhysicalCoarseWave432 histQ
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryComplexZ1ModeSum432
