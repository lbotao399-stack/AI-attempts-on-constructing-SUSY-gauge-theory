import ActualOrdinaryA0FineAliasWave432

/-! Physical A0 maps the actual coarse mesh wave to the actual
fine centered alias amplitudes A_l(p)b, retaining all aliases.
Each actual cover kernel read is already exact and absolute. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualA0FineAliasAmplitude432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:Momentum)(v:Fin 4×Fin 3→ℂ)
    (l:HistAlias step.L)(i:Fin 4)(c:Fin 3):ℂ:=
  ∑j:Fin 4,actualRegularA0Alias S step (fun k=>(p k:ℂ)) l i j*v (j,c)

theorem actualA0CellAliasAmplitude432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:Momentum)(r:LiftVector)(v:Fin 4×Fin 3→ℂ)
    (i:Fin 4)(c:Fin 3):
    (∑j:Fin 4,actualOrdinaryCellSymbol step.L
      (fun l q=>actualRegularA0Alias S step (fun k=>(q k:ℂ)) l) r p i j*v (j,c))=
    ∑l:HistAlias step.L,physicalCellPhase (physicalAliasMomentum step.L p l) r*
      actualA0FineAliasAmplitude432 S step p v l i c:=by
  unfold actualOrdinaryCellSymbol actualA0FineAliasAmplitude432
  simp_rw [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,←mul_assoc]
  exact Finset.sum_comm

theorem actualFlagshipBareA0FineAliasExpansion432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (m:LiftVector)(hM:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
    (v:Fin 4×Fin 3→ℂ)(e:ActualStationaryLink N×Fin 3):
    actualFlagshipBareComplexA0432 steps step
      (fun b=>actualPhysicalCenteredMeshWave432 M m 0 b.1.1*v (b.1.2,b.2)) e=
    ∑l:HistAlias step.L,
      actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m l)
        (((step.L-1)/2:ℕ):ℤ) e.1.1*
      actualA0FineAliasAmplitude432 (actualOrdinaryBareDiagonalHistory432 steps) step
        (actualPhysicalMeshMomentum432 M m) v l e.1.2 e.2:=by
  rw [actualFlagshipBareA0PhysicalMeshRead432 steps step hL hOdd hκ hL' hOdd' hJ hκ' m hM v e]
  unfold actualFlagshipBareA0Cell432
  rw [actualA0CellAliasAmplitude432,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [actualA0FineAliasWave432 step hNM m l e.1.1]
  ring

theorem actualCompoundA0FineAliasExpansion432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (m:LiftVector)(hM:actualPhysicalMeshMomentum432 M m∈physicalMomentumBox)
    (v:Fin 4×Fin 3→ℂ)(e:ActualStationaryLink N×Fin 3):
    actualCompoundComplexA0432 steps step
      (fun b=>actualPhysicalCenteredMeshWave432 M m 0 b.1.1*v (b.1.2,b.2)) e=
    ∑l:HistAlias step.L,
      actualPhysicalCenteredMeshWave432 N (actualA0FineMeshIndex432 M step m l)
        (((step.L-1)/2:ℕ):ℤ) e.1.1*
      actualA0FineAliasAmplitude432 (actualDiagonalHistory steps) step
        (actualPhysicalMeshMomentum432 M m) v l e.1.2 e.2:=by
  rw [actualCompoundA0PhysicalMeshRead432 steps step hL hOdd hκ hL' hOdd' hJ hκ' m hM v e]
  unfold actualOrdinaryStationaryA0Cell
  rw [actualA0CellAliasAmplitude432,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [actualA0FineAliasWave432 step hNM m l e.1.1]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareA0FineAliasExpansion432
#print axioms Step17Source.Occupied.Marked.actualCompoundA0FineAliasExpansion432
