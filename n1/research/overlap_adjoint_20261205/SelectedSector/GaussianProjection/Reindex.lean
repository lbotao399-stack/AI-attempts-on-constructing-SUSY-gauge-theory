import GaussianProjection.Block

/-! Changing the finite coordinate order preserves the normalized real and complex densities, including the Gaussian partitions. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}

omit [DecidableEq G] [DecidableEq I] in
theorem form (e : I ≃ G) (Q : Matrix G G ℝ) (z : G → ℝ) :
    originalRealQuadratic944 (Q.submatrix e e) (z ∘ e) = originalRealQuadratic944 Q z := by
  simp only [originalRealQuadratic944,star_trivial,dotProduct,mulVec,submatrix_apply,Function.comp_apply]
  rw [← e.sum_comp (fun i => z i * ∑ j, Q i j * z j)]
  exact Finset.sum_congr rfl fun i _ => congrArg (z (e i) * ·) (e.sum_comp fun j => Q (e i) j * z j)

omit [DecidableEq G] [DecidableEq I] in
theorem partition (e : I ≃ G) (Q : Matrix G G ℝ) (β : ℂ) :
    originalComplexPartition944 (Q.submatrix e e) β = originalComplexPartition944 Q β := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : G => ℝ) e).symm
  unfold originalComplexPartition944
  rw [← h.integral_comp']
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    change Complex.exp (-β*(originalRealQuadratic944 (Q.submatrix e e) (z ∘ e):ℂ)/2) = _
    rw [form])

theorem reindexed (e : I ≃ G) (C : Matrix G G ℝ) (β : ℂ) (z : G → ℝ) :
    originalJoinedDensity944 (C.submatrix e e)⁻¹ β (z ∘ e) = originalJoinedDensity944 C⁻¹ β z := by
  rw [Matrix.inv_submatrix_equiv,originalJoinedDensity944,form,partition]
  rfl

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.form
#print axioms XuGap.GaussianProjection.partition
#print axioms XuGap.GaussianProjection.reindexed
