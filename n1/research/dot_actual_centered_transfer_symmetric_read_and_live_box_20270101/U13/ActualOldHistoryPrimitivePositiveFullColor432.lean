import ActualOldHistoryBinomialPositivePhysicalMass432

/-! Actual old physical transport/error complete row/column
in the ENNReal positive path algebra, from the literal scalar
path budgets and actual AP/adjoint source. One final color
sum is paid. No separate signed physical row estimate. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal Matrix
noncomputable section

namespace ActualCountableColorPath
variable {I Read Path:Type}[Fintype I]
/-- The actual primitive path bank has one constant path label
type at each endpoint, so finite endpoint sums commute with
the exact countable scalar path sum. -/
theorem positiveRowMass_constantPath_le (A:ActualCountableColorPath I I Read)
    (hPath:∀i j,A.Path i j=Path)(i:I)(c:Fin 3)(B:ℝ)
    (hS:∀d:Fin 3,Summable(fun p:Path=>∑j:I,‖A.coeff i j (cast (hPath i j).symm p) c d‖*
      A.weight i j (cast (hPath i j).symm p)))
    (hB:∀d:Fin 3,(∑'p:Path,∑j:I,‖A.coeff i j (cast (hPath i j).symm p) c d‖*
      A.weight i j (cast (hPath i j).symm p))≤B):
    A.positiveRowMass i c≤3*ENNReal.ofReal B:=by
  unfold positiveRowMass positiveEntryMass pricedEntry
  rw [ENNReal.tsum_comm,tsum_fintype]
  calc
    _≤∑d:Fin 3,ENNReal.ofReal B:=by
      apply Finset.sum_le_sum
      intro d _
      calc
        _=∑'j:I,∑'p:Path,ENNReal.ofReal (‖A.coeff i j (cast (hPath i j).symm p) c d‖*
            A.weight i j (cast (hPath i j).symm p)):=by
          apply tsum_congr
          intro j
          exact (Equiv.cast (hPath i j)).tsum_eq _
        _=∑'p:Path,∑j:I,ENNReal.ofReal (‖A.coeff i j (cast (hPath i j).symm p) c d‖*
            A.weight i j (cast (hPath i j).symm p)):=by
          rw [ENNReal.tsum_comm,tsum_fintype]
        _=ENNReal.ofReal (∑'p:Path,∑j:I,‖A.coeff i j (cast (hPath i j).symm p) c d‖*
            A.weight i j (cast (hPath i j).symm p)):=by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun p=>Finset.sum_nonneg(fun j _=>
            mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _))) (hS d)]
          apply tsum_congr; intro p
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _)
        _≤_:=ENNReal.ofReal_le_ofReal (hB d)
    _=_:=by simp

theorem positiveColumnMass_constantPath_le (A:ActualCountableColorPath I I Read)
    (hPath:∀i j,A.Path i j=Path)(j:I)(d:Fin 3)(B:ℝ)
    (hS:∀c:Fin 3,Summable(fun p:Path=>∑i:I,‖A.coeff i j (cast (hPath i j).symm p) c d‖*
      A.weight i j (cast (hPath i j).symm p)))
    (hB:∀c:Fin 3,(∑'p:Path,∑i:I,‖A.coeff i j (cast (hPath i j).symm p) c d‖*
      A.weight i j (cast (hPath i j).symm p))≤B):
    A.positiveColumnMass j d≤3*ENNReal.ofReal B:=by
  unfold positiveColumnMass positiveEntryMass pricedEntry
  rw [ENNReal.tsum_comm,tsum_fintype]
  calc
    _≤∑c:Fin 3,ENNReal.ofReal B:=by
      apply Finset.sum_le_sum
      intro c _
      calc
        _=∑'i:I,∑'p:Path,ENNReal.ofReal (‖A.coeff i j (cast (hPath i j).symm p) c d‖*
            A.weight i j (cast (hPath i j).symm p)):=by
          apply tsum_congr; intro i
          exact (Equiv.cast (hPath i j)).tsum_eq _
        _=∑'p:Path,∑i:I,ENNReal.ofReal (‖A.coeff i j (cast (hPath i j).symm p) c d‖*
            A.weight i j (cast (hPath i j).symm p)):=by
          rw [ENNReal.tsum_comm,tsum_fintype]
        _=ENNReal.ofReal (∑'p:Path,∑i:I,‖A.coeff i j (cast (hPath i j).symm p) c d‖*
            A.weight i j (cast (hPath i j).symm p)):=by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun p=>Finset.sum_nonneg(fun i _=>
            mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _))) (hS c)]
          apply tsum_congr; intro p
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _; exact mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _)
        _≤_:=ENNReal.ofReal_le_ofReal (hB c)
    _=_:=by simp
end ActualCountableColorPath
end
end Step17Source.Occupied.Marked
