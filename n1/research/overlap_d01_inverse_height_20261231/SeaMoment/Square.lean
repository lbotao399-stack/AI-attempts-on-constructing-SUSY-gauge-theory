import SeaRatio.Result

/-! Real Hilbert–Schmidt squares and the norm of the Wilson hopping part. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}

omit [NeZero n] in
theorem symm_product (A B : Op n) : product A B = product B A := by
  have e : Matrix.trace (star (star A * B)) = Matrix.trace (star B * A) := by
    rw [star_mul,star_star]
  rw [Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose] at e
  exact (Complex.conj_re _).symm.trans (congrArg Complex.re e)

omit [NeZero n] in
theorem shift_square (A E : Op n) (t : ℝ) :
    square (A - (t:ℂ) • E) = square A - 2 * t * product E A + t^2 * square E := by
  rw [← product_self, sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg,product_expand,
    symm_product _ A,product_expand,symm_product (A + ((-t:ℝ):ℂ) • E) E,product_expand,product_self,product_self,
    symm_product A E]
  ring

theorem norm_hops (U : Config n) : ‖wilsonX U - (3:ℂ) • (1:Op n)‖ ≤ 4 := by
  rw [wilson_decomposition,add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  have h (μ) := ActualU1MatrixSpectralU01.unitary_norm _ (unit_direction U μ)
  norm_num [h]

theorem hopping_size (U : Config n) (E : Op n) :
    square (wilsonX U * E - (3:ℂ) • E) ≤ 16 * square E := by
  have h := norm_hops U
  have t : ‖wilsonX U - (3:ℂ) • (1:Op n)‖ ^ 2 ≤ 16 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)
  have e := (left_square (wilsonX U - (3:ℂ) • (1:Op n)) E).trans
    (mul_le_mul_of_nonneg_right t (square_nonneg E))
  rw [sub_mul,smul_mul_assoc,one_mul] at e
  exact e

#print axioms XuGap.SeaMoment.symm_product
#print axioms XuGap.SeaMoment.shift_square
#print axioms XuGap.SeaMoment.norm_hops
#print axioms XuGap.SeaMoment.hopping_size

end XuGap.SeaMoment
