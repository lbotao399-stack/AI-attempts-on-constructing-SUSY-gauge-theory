import XuGap.OriginalMarkedComplexGaussian944

/-! Original normalized P/A selected Gaussian comparison. The exact
finite covariance inverse identity and centered quadratic score use
the same selected coordinates. No independently chosen comparison
covariance or normalization is introduced. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem originalSelectedPrecisionDifference944
    (CA CP:Matrix ι ι ℝ) (hA:CA.PosDef) (hP:CP.PosDef) :
    CP⁻¹-CA⁻¹=CP⁻¹*(CA-CP)*CA⁻¹ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc CP⁻¹ CA CA⁻¹,
    Matrix.mul_nonsing_inv CA hA.det_pos.ne'.isUnit,Matrix.mul_one,
    
    Matrix.nonsing_inv_mul CP hP.det_pos.ne'.isUnit, Matrix.one_mul]

/-- Exact scalar summand in the centered quadratic expansion. -/
theorem originalSelectedQuadraticTerm944
    (q d z_i z_j v_i v_j t:ℝ) :
    (q+t*d)*(z_i-t*v_i)*(z_j-t*v_j)=q*z_i*z_j+
      t*(d*z_i*z_j-q*v_i*z_j-q*z_i*v_j)+
      t^2*(q*v_i*v_j-d*v_i*z_j-d*z_i*v_j)+t^3*d*v_i*v_j := by ring

#print axioms originalSelectedPrecisionDifference944
#print axioms originalSelectedQuadraticTerm944
end
end XuGap
