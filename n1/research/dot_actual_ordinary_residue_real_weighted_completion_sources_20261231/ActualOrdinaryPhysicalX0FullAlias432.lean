import ActualOrdinaryPhysicalX0Residue432
import ActualOrdinaryPhysicalX0ComplexMatrix432

/-! Actual complete physical X0 uses every fine alias in one
coarse fibre, and one coarse frame, without repeating χ per
alias. It is the same actual finite X matrix. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualPhysicalComplexMatrixActionVectorAdd432 {A B:Type}
    [Fintype A][Fintype B](X:Matrix A B ℝ)(v w:B→ℂ):
    actualPhysicalComplexMatrixAction432 X (v+w)=
      actualPhysicalComplexMatrixAction432 X v+actualPhysicalComplexMatrixAction432 X w:=by
  funext i
  simp [actualPhysicalComplexMatrixAction432,mul_add,Finset.sum_add_distrib]

theorem actualPhysicalComplexMatrixActionVectorSum432 {A B D:Type}
    [Fintype A][Fintype B][Fintype D](X:Matrix A B ℝ)(v:D→B→ℂ):
    actualPhysicalComplexMatrixAction432 X (∑d:D,v d)=
      ∑d:D,actualPhysicalComplexMatrixAction432 X (v d):=by
  funext i
  simp only [actualPhysicalComplexMatrixAction432,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

theorem actualComplexPhysicalPathZero432 (c:Fin 3)(x:Paper.Lattice N)(p:List Step):
    actualComplexPhysicalPathRead432 (0:actualPhysicalComplexPotential432 N) c x p=0:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>cases s <;> simp [actualComplexPhysicalPathRead432,actualComplexPhysicalStepRead432,ih]

theorem actualOrdinaryComplexPairXZeroFine432 (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (χ:ActualPhysicalComplexCoarseFrame432 M)(e:ActualJointGaugeSite432 N):
    actualOrdinaryComplexPairX432 step data cutF read 0 χ e=
      -χ (actualOrdinaryJointParent432 step e.1,e.2):=by
  simp [actualOrdinaryComplexPairX432,actualOrdinaryComplexPairMean432,
    actualOrdinaryComplexPairAverage432,actualComplexPhysicalPathZero432]

def actualX0FineAliasTangent432 (step:ActualOrdinaryHistoryStep)(m:LiftVector)(l:HistAlias step.L)
    (a:Fin 4×Fin 3→ℂ):ActualJointTangent432 N M→ℂ:=
  Sum.elim (fun e=>actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m l)
    (((step.L-1)/2:ℕ):ℤ) e.1.1*a (e.1.2,e.2)) (fun _=>0)

def actualX0CoarseTangent432 (m:LiftVector)(χ:Fin 3→ℂ):ActualJointTangent432 N M→ℂ:=
  Sum.elim (fun _=>0) (fun e=>actualPhysicalCenteredMeshWave432 M m 0 e.1*χ e.2)

theorem actualRectanglePhysicalX0FullAlias432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(cutC:Paper.Lattice M)(cutF:Paper.Lattice N)
    (σ:Paper.Lattice M→FrameOrder)(m:LiftVector)
    (a:HistAlias step.L→Fin 4×Fin 3→ℂ)(χ:Fin 3→ℂ)(e:ActualJointGaugeSite432 N):
    let p:=fun i=>(actualPhysicalMeshMomentum432 M m i:ℂ)
    let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
    let read:=actualOrdinaryStationaryRectangleRead432 step hNM cutC cutF σ
    actualPhysicalComplexMatrixAction432 (actualOrdinaryJointXMatrix432 step data cutF read)
      ((∑l:HistAlias step.L,actualX0FineAliasTangent432 (N:=N) (M:=M) step m l (a l))+
        actualX0CoarseTangent432 (N:=N) (M:=M) m χ) e=
      actualPhysicalCenteredMeshWave432 M m 0 (actualOrdinaryJointParent432 step e.1)*
        actualPhysicalX0ResidueMode432 step p (fun l i=>a l (i,e.2)) (χ e.2)
        (actualA0FineResidue432 step e.1):=by
  dsimp only
  let data:=actualOrdinaryStationaryRectangleData432 step hNM cutC σ
  let read:=actualOrdinaryStationaryRectangleRead432 step hNM cutC cutF σ
  have hX (v:ActualJointTangent432 N M→ℂ):actualPhysicalComplexMatrixAction432
      (actualOrdinaryJointXMatrix432 step data cutF read) v=
      actualOrdinaryComplexPairX432 step data cutF read (fun j=>v (.inl j)) (fun j=>v (.inr j)):=
    actualOrdinaryJointXComplexMatrixRead432 step hNM cutC cutF
      (actualOrdinaryStationaryRectangleLift432 step) (actualOrdinaryStationaryRectangleRoot432 step)
      σ (actualOrdinaryStationaryRectangleSamples432 step)
      (actualOrdinaryStationaryRectangleRootLift432 step) read v
  rw [actualPhysicalComplexMatrixActionVectorAdd432,actualPhysicalComplexMatrixActionVectorSum432]
  simp_rw [hX,Pi.add_apply,Finset.sum_apply,actualX0FineAliasTangent432,actualX0CoarseTangent432,
    Sum.elim_inl,Sum.elim_inr]
  simp_rw [actualRectanglePhysicalX0SingleAlias432 step hNM cutC cutF σ]
  rw [actualOrdinaryComplexPairXZeroFine432]
  unfold actualPhysicalX0ResidueMode432
  simp [Finset.mul_sum,sub_mul,mul_sub]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRectanglePhysicalX0FullAlias432
