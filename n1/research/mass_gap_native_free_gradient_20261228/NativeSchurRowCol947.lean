import Mathlib
namespace XuGap.NativeSchurRowCol947
noncomputable section
open scoped BigOperators
variable {I E:Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact finite block-matrix Schur bound, tracking actual spin-color
operator entries and both absolute row/column sums. No matrix-size
loss and no assumed row-to-operator implication. -/
theorem block_schur_energy (K:I→I→E→L[ℝ]E) (v:I→E) (q:ℝ) (hq:0≤q)
    (hr:∀ i,∑ j,‖K i j‖≤q) (hc:∀ j,∑ i,‖K i j‖≤q) :
    ∑ i,‖∑ j:I,K i j (v j)‖^2≤q^2*∑ j:I,‖v j‖^2 := by
  have hpt (i:I) : ‖∑ j:I,K i j (v j)‖^2≤q*(∑ j:I,‖K i j‖*‖v j‖^2) := by
    have hnorm : ‖∑ j:I,K i j (v j)‖≤∑ j:I,‖K i j‖*‖v j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>(K i j).le_opNorm _))
    have hh : ‖∑ j:I,K i j (v j)‖^2≤(∑ j:I,‖K i j‖*‖v j‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j:I=>Real.sqrt ‖K i j‖) (fun j:I=>Real.sqrt ‖K i j‖*‖v j‖)
    have he (j:I) : Real.sqrt ‖K i j‖*(Real.sqrt ‖K i j‖*‖v j‖)=‖K i j‖*‖v j‖ := by
      rw [←mul_assoc,Real.mul_self_sqrt (norm_nonneg _)]
    simp only [he,mul_pow,Real.sq_sqrt (norm_nonneg _)] at hCS
    exact hh.trans (hCS.trans (mul_le_mul_of_nonneg_right (hr i) (Finset.sum_nonneg (fun j _=>mul_nonneg (norm_nonneg _) (sq_nonneg _)))))
  calc
    _≤∑ i:I,q*∑ j:I,‖K i j‖*‖v j‖^2:=Finset.sum_le_sum (fun i _=>hpt i)
    _=q*∑ j:I,(∑ i:I,‖K i j‖)*‖v j‖^2:=by
      rw [←Finset.mul_sum,Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _≤q*∑ j:I,q*‖v j‖^2:=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _))) hq
    _=_:=by rw [←Finset.mul_sum]; ring

end
end XuGap.NativeSchurRowCol947
#print axioms XuGap.NativeSchurRowCol947.block_schur_energy
