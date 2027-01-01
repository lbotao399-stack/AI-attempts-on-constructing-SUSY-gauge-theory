import ActualOrdinaryQ1ResidueBank432

/-! Literal centered straight connector alias read in the
counting-only physical residue carrier: one ordered sample
and one true forward stored link index. Rebind to histFilter
is exact on the actual distributed reciprocal alias wave. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix

theorem actualQ1ResidueStoredPoint432 (step:ActualOrdinaryHistoryStep)
    (j:ActualQ1ResidueKey432 step):
    (actualQ1ResidueTarget432 step j).1=
      actualOrdinaryPeriodicLift (actualSmoothRoot step.L (0:Paper.Lattice (1:ℕ+)))
        (actualQ1LiftedStoredOffset432 step j):=by
  funext i
  simp [actualQ1ResidueTarget432,actualOrdinaryPeriodicLift,actualSmoothRoot,add_comm]

theorem actualQ1ResidueAliasOccurrence432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(a:Fin 4→ℂ)(j:ActualQ1ResidueKey432 step):
    actualQ1ResiduePhase432 step p j*
      actualX0ResidueAliasInput432 step l a (actualQ1ResidueTarget432 step j)=
      Complex.exp (Complex.I*∑i:Fin 4,histAliasMomentum step.L p l i*
        (actualQ1LiftedStoredOffset432 step j i:ℂ))*a j.1:=by
  unfold actualQ1ResiduePhase432 actualX0ResidueAliasInput432
  rw [actualQ1ResidueStoredPoint432,actualX0ResidueStoredWave432,←mul_assoc,←Complex.exp_add]
  congr 2
  unfold dotLift
  push_cast
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold histAliasMomentum actualPhysicalMeshMomentum432 actualX0ResidueAliasIndex432 actualOrdinaryResiduePeriod432
  push_cast
  ring

theorem actualQ1ResidueAliasRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(a:Fin 4→ℂ)(i:Fin 4):
    ((actualQ1ResidueMatrix432 step p).mulVec (actualX0ResidueAliasInput432 step l a)) i=
      histFilter step.L step.J (histAliasMomentum step.L p l) i*a i:=by
  let k:=histAliasMomentum step.L p l
  unfold actualQ1ResidueMatrix432
  rw [actualPhysicalOccurrenceMatrixRowAction432]
  rw [←(actualQ1SourceFiberEquiv432 step i).symm.sum_comp,Fintype.sum_prod_type]
  simp_rw [actualQ1ResidueAliasOccurrence432]
  change (actualQ1ResidueWeight432 step:ℂ)*
      (∑d:ActualFirstVariableOffsetChoice step.L step.J,∑r:Fin step.L,
        Complex.exp (Complex.I*∑j:Fin 4,k j*
          (actualQ1LiftedStoredOffset432 step (i,d,r) j:ℂ))*a i)=_
  have h (d:ActualFirstVariableOffsetChoice step.L step.J)(r:Fin step.L):
      Complex.exp (Complex.I*∑j:Fin 4,k j*(actualQ1LiftedStoredOffset432 step (i,d,r) j:ℂ))=
        Complex.exp (Complex.I*∑j:Fin 4,k j*(actualFirstVariableOffset step.L step.J d j:ℂ))*
        Complex.exp (Complex.I*k i*(r.val:ℂ)):=by
    rw [←Complex.exp_add]
    congr 1
    unfold actualQ1LiftedStoredOffset432
    simp_rw [Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib,Pi.single_apply]
    simp [mul_add,mul_assoc]
  simp_rw [h,←mul_assoc,←Finset.sum_mul,←Finset.mul_sum]
  unfold histFilter actualQ1ResidueWeight432
  have hLine:histLine step.L k i=∑r:Fin step.L,Complex.exp (Complex.I*k i*(r.val:ℂ)):=by
    unfold histLine; apply Finset.sum_congr rfl; intro r _; congr 1; ring
  rw [←hLine]
  have hBox:=actualPhysicalOrderedBoxMean432 step.L step.J step.hL k
  push_cast
  linear_combination (histLine step.L k i*a i)*hBox

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualQ1ResidueAliasRead432
