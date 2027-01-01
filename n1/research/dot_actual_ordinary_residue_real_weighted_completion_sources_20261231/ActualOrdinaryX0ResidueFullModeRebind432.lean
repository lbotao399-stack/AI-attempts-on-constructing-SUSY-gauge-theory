import ActualOrdinaryX0ResidueAliasFullRebind432

/-! Full finite alias-to-residue X0 read with the true
distributed phase. This is the physical matrix whose
positive phase Schur bound was registered, not another fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

theorem actualX0ResidueFullFineModeRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step)):
    actualX0ResidueDistributedPhase432 step p x*
      ((actualX0ResiduePhaseMatrix432 step p).mulVec
        (∑l:HistAlias step.L,actualX0ResidueAliasInput432 step l (a l))) x=
      actualPhysicalX0ResidueMode432 step p a 0 (actualA0FineResidue432 step x):=by
  unfold Matrix.mulVec dotProduct
  simp_rw [Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [←Finset.mul_sum]
  change (∑l:HistAlias step.L,actualX0ResidueDistributedPhase432 step p x*
    ((actualX0ResiduePhaseMatrix432 step p).mulVec (actualX0ResidueAliasInput432 step l (a l))) x)=_
  simp_rw [actualX0ResidueMatrixAliasRead432]
  simp [actualPhysicalX0ResidueMode432]

theorem actualX0ResidueAliasInputPhase432 (step:ActualOrdinaryHistoryStep)
    (l:HistAlias step.L)(a:Fin 4→ℂ)
    (e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4):
    actualX0ResidueAliasInput432 step l a e=
      actualAliasPhysicalPhase432 step.L 0 l (actualA0FineResidue432 step e.1)*a e.2:=by
  have hNM:(actualOrdinaryResiduePeriod432 step).val=step.L*(1:ℕ+).val:=by simp [actualOrdinaryResiduePeriod432]
  have he:actualX0ResidueAliasIndex432 step l=actualA0FineMeshIndex432 (1:ℕ+) step 0 l:=by
    funext i; simp [actualX0ResidueAliasIndex432,actualA0FineMeshIndex432]
  unfold actualX0ResidueAliasInput432
  rw [he,actualA0FineAliasWave432 step hNM,actualA0PhysicalCellPhaseEq432,
    actualX0ResidueCoarseSingletonWave432,one_mul]
  congr 1
  have h0:(fun i=>(actualPhysicalMeshMomentum432 (1:ℕ+) 0 i:ℂ))=(0:HistMomentum):=by
    funext i; simp [actualPhysicalMeshMomentum432]
  rw [h0]

theorem actualX0ResidueAliasPhaseSplit432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(x:Paper.Lattice (actualOrdinaryResiduePeriod432 step)):
    actualAliasPhysicalPhase432 step.L p l (actualA0FineResidue432 step x)=
      actualX0ResidueDistributedPhase432 step p x*
        actualAliasPhysicalPhase432 step.L 0 l (actualA0FineResidue432 step x):=by
  unfold actualAliasPhysicalPhase432 actualX0ResidueDistributedPhase432
  rw [←Complex.exp_add]
  congr 1
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold histAliasMomentum actualA0FineResidue432 actualOrdinaryStationaryOffset
  push_cast
  ring

theorem actualX0ResidueFullAliasMatrixRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(x:Paper.Lattice (actualOrdinaryResiduePeriod432 step)):
    ((actualX0ResiduePhaseMatrix432 step p).mulVec
      (fun e=>actualPhysicalResidueSynthesis432 step.L 0 (fun l=>a l e.2)
        (actualA0FineResidue432 step e.1))) x=
      actualPhysicalResidueSynthesis432 step.L 0 (actualPhysicalX0AliasMode432 step p a 0)
        (actualA0FineResidue432 step x):=by
  have h:=actualX0ResidueFullFineModeRead432 step p a x
  have he:(∑l:HistAlias step.L,actualX0ResidueAliasInput432 step l (a l))=
      fun e=>actualPhysicalResidueSynthesis432 step.L 0 (fun l=>a l e.2)
        (actualA0FineResidue432 step e.1):=by
    funext e
    rw [Finset.sum_apply]
    simp_rw [actualX0ResidueAliasInputPhase432]
    rfl
  rw [he,←congrFun (actualPhysicalX0AliasSynthesis432 step p a 0)
    (actualA0FineResidue432 step x)] at h
  unfold actualPhysicalResidueSynthesis432 at h ⊢
  simp_rw [actualX0ResidueAliasPhaseSplit432, mul_assoc,←Finset.mul_sum] at h
  apply (mul_left_cancel₀ (Complex.exp_ne_zero _))
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0ResidueFullAliasMatrixRead432
