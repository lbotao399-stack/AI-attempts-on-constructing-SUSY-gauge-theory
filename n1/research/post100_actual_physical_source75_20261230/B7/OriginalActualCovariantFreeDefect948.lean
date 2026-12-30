import OriginalActualCompletePathMatrix948
import XuGap.ActualU1AdjointAlgebraU01

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualCovariantFreeDefect948
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01
open OriginalActualCompletePathMatrix948
noncomputable section
variable {k : Type} [Fintype k] [DecidableEq k]

/-- Original free spatial/spin convolution occurrence coefficient,
with the actual native SU2 parallel transport on that occurrence.
The native adjoint color product is evaluated before summing paths. -/
structure CovariantPaths (k : Type) where
  numerical : PathMatrix k k
  transport : ∀ i j, numerical.Path i j → SU2

def dressed (W : CovariantPaths k) : PathMatrix (k × Fin 3) (k × Fin 3) where
  Path i j := W.numerical.Path i.1 j.1
  finite i j := W.numerical.finite i.1 j.1
  coef i j p := W.numerical.coef i.1 j.1 p * adMatrix (W.transport i.1 j.1 p) i.2 j.2
  weight i j := W.numerical.weight i.1 j.1
  weight_nonneg i j := W.numerical.weight_nonneg i.1 j.1

/-- Actual ordered free numeric path pair with the genuine gauge
transport product. No gauge-dependent fitted coefficient. -/
def covariantMul (A B : CovariantPaths k) : CovariantPaths k where
  numerical := mulPath A.numerical B.numerical
  transport i j p := A.transport i p.1 p.2.1 * B.transport p.1 j p.2.2

omit [DecidableEq k] in
theorem dressed_mul_signed (A B : CovariantPaths k) :
    signed (dressed (covariantMul A B)) = signed (dressed A)*signed (dressed B) := by
  ext i j
  letI : ∀ r : k, Fintype (A.numerical.Path i.1 r) := fun r => A.numerical.finite i.1 r
  letI : ∀ r : k, Fintype (B.numerical.Path r j.1) := fun r => B.numerical.finite r j.1
  simp only [signed, dressed, covariantMul, mulPath, Matrix.mul_apply, Fintype.sum_sigma,
    Fintype.sum_prod_type, adjoint_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Finset.sum_mul, Finset.mul_sum]
  let f := fun (p : A.numerical.Path i.1 r) (q : B.numerical.Path r j.1) (c : Fin 3) =>
    A.numerical.coef i.1 r p * B.numerical.coef r j.1 q *
      (adMatrix (A.transport i.1 r p) i.2 c * adMatrix (B.transport r j.1 q) c j.2)
  calc
    _ = ∑ q : B.numerical.Path r j.1, ∑ p : A.numerical.Path i.1 r, ∑ c : Fin 3, f p q c :=
      Finset.sum_comm
    _ = ∑ q : B.numerical.Path r j.1, ∑ c : Fin 3, ∑ p : A.numerical.Path i.1 r, f p q c := by
      apply Finset.sum_congr rfl
      intro q _
      exact Finset.sum_comm
    _ = ∑ c : Fin 3, ∑ q : B.numerical.Path r j.1, ∑ p : A.numerical.Path i.1 r, f p q c :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro p _
      dsimp [f]
      ring

/-- Actual grouped transport discrepancy on each original free
occurrence. The chosen common physical endpoint path retains its
native transport Q, never a changed signed numerical coefficient. -/
def groupedDifference (W : CovariantPaths k) (Q : k → k → SU2) :
    PathMatrix (k × Fin 3) (k × Fin 3) where
  Path i j := W.numerical.Path i.1 j.1
  finite i j := W.numerical.finite i.1 j.1
  coef i j p := W.numerical.coef i.1 j.1 p *
    (adMatrix (W.transport i.1 j.1 p) i.2 j.2 - adMatrix (Q i.1 j.1) i.2 j.2)
  weight i j := W.numerical.weight i.1 j.1
  weight_nonneg i j := W.numerical.weight_nonneg i.1 j.1

def commonDressed (W : CovariantPaths k) (Q : k → k → SU2) :
    Matrix (k × Fin 3) (k × Fin 3) ℂ :=
  fun i j => signed W.numerical i.1 j.1 * adMatrix (Q i.1 j.1) i.2 j.2

omit [Fintype k] [DecidableEq k] in
theorem groupedDifference_signed (W : CovariantPaths k) (Q : k → k → SU2) :
    signed (groupedDifference W Q) = signed (dressed W)-commonDressed W Q := by
  ext i j
  letI := W.numerical.finite i.1 j.1
  simp only [signed, groupedDifference, dressed, commonDressed, Matrix.sub_apply,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]

omit [Fintype k] in
/-- Physical diagonal zero displacement has the actual zero-length
unit transport. The free involution is numerical on spatial/spin
slots, proved in the earlier flat source, not assumed for the gauged W. -/
theorem commonDressed_one (W : CovariantPaths k) (Q : k → k → SU2)
    (hW : signed W.numerical=1) (hQ : ∀ i,Q i i=1) : commonDressed W Q=1 := by
  ext i j
  rw [commonDressed, hW]
  by_cases h : i.1=j.1
  · rw [Matrix.one_apply, if_pos h, one_mul, h, hQ, adjoint_one]
    simp [Matrix.one_apply, Prod.ext_iff, h]
  · simp [Matrix.one_apply, h, Prod.ext_iff]

/-- The genuine actual grouped free defect, W_cov²−I, whose source
coefficients are individual transported differences and not entrywise
absolute values of a falsely small ungrouped signed matrix. -/
theorem groupedFreeDefect (W : CovariantPaths k) (Q : k → k → SU2)
    (hW : signed W.numerical*signed W.numerical=1)
    (hQ : ∀ i,Q i i=1) :
    signed (groupedDifference (covariantMul W W) Q) =
      signed (dressed W)*signed (dressed W)-1 := by
  rw [groupedDifference_signed, dressed_mul_signed]
  congr 1
  apply commonDressed_one
  · exact (signed_mulPath W.numerical W.numerical).trans hW
  · exact hQ

end
end XuGap.OriginalActualCovariantFreeDefect948
#print axioms XuGap.OriginalActualCovariantFreeDefect948.dressed_mul_signed
#print axioms XuGap.OriginalActualCovariantFreeDefect948.groupedDifference_signed
#print axioms XuGap.OriginalActualCovariantFreeDefect948.groupedFreeDefect
