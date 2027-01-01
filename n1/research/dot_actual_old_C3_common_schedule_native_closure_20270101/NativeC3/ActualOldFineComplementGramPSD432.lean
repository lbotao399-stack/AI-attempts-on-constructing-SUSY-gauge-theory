import ActualOldFineComplementGramQuadratic432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder MatrixOrder
theorem actualOldFineComplementGramPSD432 {I K A:Type}[Fintype I][Fintype K][Fintype A]
    (F:A→Matrix I K ℂ)(C:Matrix I K ℂ)(c d:ℝ)
    (h:∀u:K→ℂ,c*∑a:A,actualHistVecNormSq432 (F a*ᵥu)≤d*actualHistVecNormSq432 (C*ᵥu)):
    ((d:ℂ) • (Cᴴ*C)-(c:ℂ) • (∑a:A,(F a)ᴴ*F a)).PosSemidef:=by
  have hH:(∑a:A,(F a)ᴴ*F a).IsHermitian:=by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    simp [Matrix.conjTranspose_mul]
  have hC:(Cᴴ*C).IsHermitian:=Matrix.isHermitian_conjTranspose_mul_self C
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((hC.smul (by unfold IsSelfAdjoint; simp)).sub (hH.smul (by unfold IsSelfAdjoint; simp)))
  intro u
  rw [Matrix.sub_mulVec,dotProduct_sub,actualOldFineComplementGramQuadraticSum432]
  rw [Matrix.smul_mulVec,dotProduct_smul,actualOldFineComplementGramQuadratic432]
  change 0≤(d:ℂ)*(actualHistVecNormSq432 (C*ᵥu):ℂ)-
    ((c*∑a:A,actualHistVecNormSq432 (F a*ᵥu):ℝ):ℂ)
  rw [←Complex.ofReal_mul,←Complex.ofReal_sub]
  exact_mod_cast sub_nonneg.mpr (h u)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementGramPSD432
