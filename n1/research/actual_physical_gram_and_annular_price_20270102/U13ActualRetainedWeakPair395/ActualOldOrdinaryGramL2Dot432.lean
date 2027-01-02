import ActualOldOrdinaryGramAliasL2Maps432
/-! Finite exact Hermitian inner coordinate identities in the same
Euclidean norm used by actual normal solution. No infinite or
dimension-dependent row max norm conversion. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix Complex
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 1200000
variable {I J:Type*}[Fintype I][Fintype J]

theorem actualOldOrdinaryGramL2DotSelf432(x:I→ℂ):
    dotProduct (star x) x=((actualOldOrdinaryGramL2Vec432 x)^2:ℝ):=by
  rw [actualOldOrdinaryGramL2VecSq432]
  push_cast
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply,Complex.star_def]
  rw [←Complex.normSq_eq_conj_mul_self,←Complex.sq_norm]
  push_cast <;> rfl

theorem actualOldOrdinaryGramL2DotNorm432(x y:I→ℂ):
    ‖dotProduct (star x) y‖≤actualOldOrdinaryGramL2Vec432 x*actualOldOrdinaryGramL2Vec432 y:=by
  unfold dotProduct
  calc
    _≤∑i:I,‖(star x) i*y i‖:=norm_sum_le _ _
    _=∑i:I,‖x i‖*‖y i‖:=by
      apply Finset.sum_congr rfl;intro i _;rw [norm_mul];simp
    _≤Real.sqrt (∑i:I,‖x i‖^2)*Real.sqrt (∑i:I,‖y i‖^2):=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _=_:=by rw [←actualOldOrdinaryGramL2VecSqrt432,←actualOldOrdinaryGramL2VecSqrt432]

theorem actualOldOrdinaryGramL2DotAdjoint432(A:Matrix I J ℂ)(x:I→ℂ)(y:J→ℂ):
    dotProduct (star x) (A*ᵥ y)=dotProduct (star (Aᴴ*ᵥ x)) y:=by
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_sum,star_mul,Matrix.conjTranspose_apply,star_star,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2DotSelf432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2DotNorm432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramL2DotAdjoint432
