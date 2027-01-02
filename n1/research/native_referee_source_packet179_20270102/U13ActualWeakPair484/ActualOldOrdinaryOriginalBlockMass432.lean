import ActualOldOrdinaryCountablePositiveLinear432
/-! Full three-color matrix coefficient absolute mass on the literal
physical occurrence, only after grouping. The complete site/spin
row and column prices cost exactly the three external color choices,
not an unrelated color decomposition or a volume factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1000000
variable {I J Read:Type}

def actualOldOrdinaryOriginalBlockNorm432(B:ActualColorBlock):ℝ:=∑c:Fin 3,∑e:Fin 3,‖B c e‖

theorem actualOldOrdinaryOriginalBlockEntryLe432(B:ActualColorBlock)(c e:Fin 3):
    ‖B c e‖≤actualOldOrdinaryOriginalBlockNorm432 B:=by
  exact (Finset.single_le_sum (fun d _=>norm_nonneg (B c d)) (Finset.mem_univ e)).trans
    (Finset.single_le_sum (fun d _=>Finset.sum_nonneg (fun f _=>norm_nonneg (B d f))) (Finset.mem_univ c))

theorem actualOldOrdinaryOriginalBlockNormNonneg432(B:ActualColorBlock):0≤actualOldOrdinaryOriginalBlockNorm432 B:=by
  unfold actualOldOrdinaryOriginalBlockNorm432
  positivity

def actualOldOrdinaryOriginalPricedBlock432(A:ActualCountableColorPath I J Read)(i:I)(j:J)(p:A.Path i j):ℝ≥0∞:=
  ENNReal.ofReal (actualOldOrdinaryOriginalBlockNorm432 (A.coeff i j p)*A.weight i j p)

theorem actualOldOrdinaryOriginalPricedBlockSum432(A:ActualCountableColorPath I J Read)(i:I)(j:J)(p:A.Path i j):
    actualOldOrdinaryOriginalPricedBlock432 A i j p=∑c:Fin 3,∑e:Fin 3,A.pricedEntry i j p c e:=by
  unfold actualOldOrdinaryOriginalPricedBlock432 actualOldOrdinaryOriginalBlockNorm432 ActualCountableColorPath.pricedEntry
  simp only [Finset.sum_mul]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro c _
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro e _
    exact mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _)
  · intro c _
    exact Finset.sum_nonneg (fun e _=>mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _))

theorem actualOldOrdinaryOriginalBlockRowMass432(A:ActualCountableColorPath I J Read)(b:ℝ≥0∞)
    (h:∀i c,A.positiveRowMass i c≤b)(i:I):
    ∑'j:J,∑'p:A.Path i j,actualOldOrdinaryOriginalPricedBlock432 A i j p≤3*b:=by
  simp only [actualOldOrdinaryOriginalPricedBlockSum432]
  calc
    _=∑'j:J,∑'p:A.Path i j,∑'c:Fin 3,∑'e:Fin 3,A.pricedEntry i j p c e:=by
      apply tsum_congr
      intro j
      apply tsum_congr
      intro p
      simp only [tsum_fintype]
    _=∑'c:Fin 3, A.positiveRowMass i c:=by
      unfold ActualCountableColorPath.positiveRowMass ActualCountableColorPath.positiveEntryMass
      calc
        _=∑'j:J,∑'c:Fin 3,∑'p:A.Path i j,∑'e:Fin 3,A.pricedEntry i j p c e:=by
          apply tsum_congr
          intro j
          exact ENNReal.tsum_comm
        _=∑'c:Fin 3,∑'j:J,∑'p:A.Path i j,∑'e:Fin 3,A.pricedEntry i j p c e:=ENNReal.tsum_comm
        _=_:=by
          apply tsum_congr
          intro c
          apply tsum_congr
          intro j
          exact ENNReal.tsum_comm
    _≤∑'c:Fin 3,b:=ENNReal.tsum_le_tsum (h i)
    _=_:=by simp [tsum_fintype,Finset.sum_const,nsmul_eq_mul]

theorem actualOldOrdinaryOriginalBlockColumnMass432(A:ActualCountableColorPath I J Read)(b:ℝ≥0∞)
    (h:∀j e,A.positiveColumnMass j e≤b)(j:J):
    ∑'i:I,∑'p:A.Path i j,actualOldOrdinaryOriginalPricedBlock432 A i j p≤3*b:=by
  simp only [actualOldOrdinaryOriginalPricedBlockSum432]
  calc
    _=∑'i:I,∑'p:A.Path i j,∑'c:Fin 3,∑'e:Fin 3,A.pricedEntry i j p c e:=by
      apply tsum_congr
      intro i
      apply tsum_congr
      intro p
      simp only [tsum_fintype]
    _=∑'e:Fin 3,A.positiveColumnMass j e:=by
      simp only [ActualCountableColorPath.positiveColumnMass,ActualCountableColorPath.positiveEntryMass]
      calc
        _=∑'i:I,∑'p:A.Path i j,∑'e:Fin 3,∑'c:Fin 3,A.pricedEntry i j p c e:=by
          apply tsum_congr
          intro i
          apply tsum_congr
          intro p
          exact ENNReal.tsum_comm
        _=∑'i:I,∑'e:Fin 3,∑'p:A.Path i j,∑'c:Fin 3,A.pricedEntry i j p c e:=by
          apply tsum_congr
          intro i
          exact ENNReal.tsum_comm
        _=∑'e:Fin 3,∑'i:I,∑'p:A.Path i j,∑'c:Fin 3,A.pricedEntry i j p c e:=ENNReal.tsum_comm
        _=_:=by
          apply tsum_congr
          intro e
          apply tsum_congr
          intro i
          exact ENNReal.tsum_comm
    _≤∑'e:Fin 3,b:=ENNReal.tsum_le_tsum (h j)
    _=_:=by simp [tsum_fintype,Finset.sum_const,nsmul_eq_mul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBlockEntryLe432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBlockNormNonneg432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPricedBlockSum432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBlockRowMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBlockColumnMass432
