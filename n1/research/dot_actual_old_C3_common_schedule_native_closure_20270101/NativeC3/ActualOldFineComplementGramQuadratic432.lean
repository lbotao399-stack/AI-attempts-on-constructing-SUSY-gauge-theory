import ActualOldFineComplementGram432
import ActualHistoryC3QuadraticCore432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
theorem actualOldFineComplementGramQuadratic432 {I K:Type}[Fintype I][Fintype K]
    (A:Matrix I K ℂ)(u:K→ℂ):
    star u ⬝ᵥ ((Aᴴ*A)*ᵥu)=(actualHistVecNormSq432 (A*ᵥu):ℂ):=by
  rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star]
  exact actualHistVecPairSelf432 _
theorem actualOldFineComplementGramQuadraticSum432 {I K A:Type}[Fintype I][Fintype K][Fintype A]
    (F:A→Matrix I K ℂ)(u:K→ℂ)(c:ℝ):
    star u ⬝ᵥ (((c:ℂ) • (∑a:A,(F a)ᴴ*F a))*ᵥu)=
      ((c * ∑a:A,actualHistVecNormSq432 (F a*ᵥu):ℝ):ℂ):=by
  rw [Matrix.smul_mulVec,dotProduct_smul,Matrix.sum_mulVec,dotProduct_sum]
  simp_rw [actualOldFineComplementGramQuadratic432]
  push_cast
  rfl
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementGramQuadratic432
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementGramQuadraticSum432
