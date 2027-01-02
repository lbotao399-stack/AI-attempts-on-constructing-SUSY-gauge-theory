import ActualOldOrdinaryOriginalBlockMass432
/-! Complete positive scalar block path product on the original Sigma
intermediate spin/site and all ordered path labels. No finite
volume factor or separate intermediate color sign cancellation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1000000
variable {I J K Read:Type}

theorem actualOldOrdinaryOriginalScalarProductRow432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (f:∀i j,A.Path i j→ℝ≥0∞)(g:∀j k,B.Path j k→ℝ≥0∞)
    (x y:ℝ≥0∞)(hf:∀i,∑'j:J,∑'p:A.Path i j,f i j p≤x)(hg:∀j,∑'k:K,∑'q:B.Path j k,g j k q≤y)(i:I):
    ∑'k:K,∑'p:(A.mul B).Path i k,f i p.1 p.2.1*g p.1 k p.2.2≤x*y:=by
  change (∑'k:K,∑'p:(Σ j:J,A.Path i j×B.Path j k),f i p.1 p.2.1*g p.1 k p.2.2)≤_
  simp only [ENNReal.tsum_sigma',ENNReal.tsum_prod',ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  calc
    _=∑'j:J,∑'p:A.Path i j,f i j p*(∑'k:K,∑'q:B.Path j k,g j k q):=by
      apply tsum_congr
      intro j
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro p
      rw [ENNReal.tsum_mul_left]
    _≤∑'j:J,∑'p:A.Path i j,f i j p*y:=
      ENNReal.tsum_le_tsum (fun j=>ENNReal.tsum_le_tsum (fun p=>mul_le_mul_left' (hg j) _))
    _≤_:=by simp only [ENNReal.tsum_mul_right];exact mul_le_mul_right' (hf i) y

theorem actualOldOrdinaryOriginalScalarProductColumn432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (f:∀i j,A.Path i j→ℝ≥0∞)(g:∀j k,B.Path j k→ℝ≥0∞)
    (x y:ℝ≥0∞)(hf:∀j,∑'i:I,∑'p:A.Path i j,f i j p≤x)(hg:∀k,∑'j:J,∑'q:B.Path j k,g j k q≤y)(k:K):
    ∑'i:I,∑'p:(A.mul B).Path i k,f i p.1 p.2.1*g p.1 k p.2.2≤x*y:=by
  change (∑'i:I,∑'p:(Σ j:J,A.Path i j×B.Path j k),f i p.1 p.2.1*g p.1 k p.2.2)≤_
  simp only [ENNReal.tsum_sigma']
  rw [ENNReal.tsum_comm]
  calc
    _=∑'j:J,∑'q:B.Path j k,(∑'i:I,∑'p:A.Path i j,f i j p)*g j k q:=by
      apply tsum_congr
      intro j
      simp only [ENNReal.tsum_prod']
      calc
        _=∑'i:I,∑'q:B.Path j k,∑'p:A.Path i j,f i j p*g j k q:=by
          apply tsum_congr
          intro i
          exact ENNReal.tsum_comm
        _=∑'q:B.Path j k,∑'i:I,∑'p:A.Path i j,f i j p*g j k q:=ENNReal.tsum_comm
        _=_:=by simp only [ENNReal.tsum_mul_right]
    _≤∑'j:J,∑'q:B.Path j k,x*g j k q:=
      ENNReal.tsum_le_tsum (fun j=>ENNReal.tsum_le_tsum (fun q=>mul_le_mul_right' (hf j) _))
    _≤_:=by simp only [ENNReal.tsum_mul_left];exact mul_le_mul_left' (hg k) x

theorem actualOldOrdinaryOriginalBlockRowReindex432(A B:ActualCountableColorPath I J Read)
    (shape:∀i j,A.Path i j≃B.Path i j)(b:ℝ≥0∞)(h:∀i c,B.positiveRowMass i c≤b)(i:I):
    ∑'j:J,∑'p:A.Path i j,actualOldOrdinaryOriginalPricedBlock432 B i j (shape i j p)≤3*b:=by
  refine le_trans ?_ (actualOldOrdinaryOriginalBlockRowMass432 B b h i)
  apply le_of_eq
  apply tsum_congr
  intro j
  exact (shape i j).tsum_eq _

theorem actualOldOrdinaryOriginalBlockColumnReindex432(A B:ActualCountableColorPath I J Read)
    (shape:∀i j,A.Path i j≃B.Path i j)(b:ℝ≥0∞)(h:∀j e,B.positiveColumnMass j e≤b)(j:J):
    ∑'i:I,∑'p:A.Path i j,actualOldOrdinaryOriginalPricedBlock432 B i j (shape i j p)≤3*b:=by
  refine le_trans ?_ (actualOldOrdinaryOriginalBlockColumnMass432 B b h j)
  apply le_of_eq
  apply tsum_congr
  intro i
  exact (shape i j).tsum_eq _
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalScalarProductRow432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalScalarProductColumn432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBlockRowReindex432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBlockColumnReindex432
