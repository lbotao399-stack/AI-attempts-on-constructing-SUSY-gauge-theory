import Mathlib.Analysis.CStarAlgebra.Matrix
/-! Exact finite coordinate Euclidean norm for the actual alias
graph vectors; basic triangle, scalar and operator price, no
dimension-dependent max norm surrogate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 1000000
variable {I J:Type*}[Fintype I][Fintype J]

def actualOldOrdinaryGramL2Vec432(f:I→ℂ):ℝ:=‖(EuclideanSpace.equiv I ℂ).symm f‖

theorem actualOldOrdinaryGramL2VecNonneg432(f:I→ℂ):0≤actualOldOrdinaryGramL2Vec432 f:=norm_nonneg _

theorem actualOldOrdinaryGramL2VecSq432(f:I→ℂ):
    actualOldOrdinaryGramL2Vec432 f^2=∑i,‖f i‖^2:=by
  exact EuclideanSpace.norm_sq_eq _

theorem actualOldOrdinaryGramL2VecAdd432(f g:I→ℂ):
    actualOldOrdinaryGramL2Vec432 (f+g)≤actualOldOrdinaryGramL2Vec432 f+actualOldOrdinaryGramL2Vec432 g:=by
  exact norm_add_le _ _

theorem actualOldOrdinaryGramL2VecSub432(f g:I→ℂ):
    actualOldOrdinaryGramL2Vec432 (f-g)≤actualOldOrdinaryGramL2Vec432 f+actualOldOrdinaryGramL2Vec432 g:=by
  exact norm_sub_le _ _

theorem actualOldOrdinaryGramL2VecSmul432(a:ℂ)(f:I→ℂ):
    actualOldOrdinaryGramL2Vec432 (a•f)=‖a‖*actualOldOrdinaryGramL2Vec432 f:=by
  exact norm_smul a ((EuclideanSpace.equiv I ℂ).symm f)

theorem actualOldOrdinaryGramL2MulVec432 [DecidableEq I][DecidableEq J](A:Matrix I J ℂ)(f:J→ℂ):
    actualOldOrdinaryGramL2Vec432 (A*ᵥ f)≤‖A‖*actualOldOrdinaryGramL2Vec432 f:=
  Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv J ℂ).symm f)

theorem actualOldOrdinaryGramL2VecZero432:
    actualOldOrdinaryGramL2Vec432 (0:I→ℂ)=0:=by
  exact norm_zero

theorem actualOldOrdinaryGramL2VecSum432 {K:Type*}[Fintype K](F:K→I→ℂ):
    actualOldOrdinaryGramL2Vec432 (∑k,F k)≤∑k,actualOldOrdinaryGramL2Vec432 (F k):=by
  classical
  unfold actualOldOrdinaryGramL2Vec432
  rw [map_sum]
  exact norm_sum_le _ _

theorem actualOldOrdinaryGramL2ProdSq432(f:I×J→ℂ):
    actualOldOrdinaryGramL2Vec432 f^2=∑i:I,actualOldOrdinaryGramL2Vec432 (fun j:J=>f (i,j))^2:=by
  rw [actualOldOrdinaryGramL2VecSq432,Fintype.sum_prod_type]
  simp_rw [actualOldOrdinaryGramL2VecSq432]

theorem actualOldOrdinaryGramL2SumSq432(f:I⊕J→ℂ):
    actualOldOrdinaryGramL2Vec432 f^2=
      actualOldOrdinaryGramL2Vec432 (fun i:I=>f (.inl i))^2+
      actualOldOrdinaryGramL2Vec432 (fun j:J=>f (.inr j))^2:=by
  rw [actualOldOrdinaryGramL2VecSq432,Fintype.sum_sum_type]
  simp_rw [actualOldOrdinaryGramL2VecSq432]

theorem actualOldOrdinaryGramL2VecCongr432(e:I≃J)(f:J→ℂ):
    actualOldOrdinaryGramL2Vec432 (f∘e)=actualOldOrdinaryGramL2Vec432 f:=by
  have h:actualOldOrdinaryGramL2Vec432 (f∘e)^2=actualOldOrdinaryGramL2Vec432 f^2:=by
    rw [actualOldOrdinaryGramL2VecSq432,actualOldOrdinaryGramL2VecSq432]
    exact e.sum_comp (fun j:J=>‖f j‖^2)
  nlinarith [actualOldOrdinaryGramL2VecNonneg432 (f∘e),actualOldOrdinaryGramL2VecNonneg432 f]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2VecSq432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2VecAdd432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2VecSub432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2VecSmul432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2MulVec432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2VecSum432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2ProdSq432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2SumSq432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2VecCongr432
