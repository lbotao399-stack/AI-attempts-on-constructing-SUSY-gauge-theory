import SeedAnnulus.Products

/-! The inverse metric times the exact doubled two-form Gram matrix is the identity. Symmetry and the range projector follow algebraically. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open Matrix
open scoped Matrix
variable {I U : Type} [Fintype I] [Fintype U] [DecidableEq I]
    {J : Matrix U I ℝ} {H : Matrix I I ℝ}

def Inverse (J : Matrix U I ℝ) (H : Matrix I I ℝ) :=
  H*(Jᵀ*J) = 1

theorem Inverse.symm (h : Inverse J H) : Hᵀ = H := by
  unfold Inverse at h
  have e := congrArg Matrix.transpose h
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_one] at e
  calc
    Hᵀ = H*(Jᵀ*J)*Hᵀ := by rw [h,one_mul]
    _ = H := by rw [Matrix.mul_assoc,e,Matrix.mul_one]

theorem Inverse.right (h : Inverse J H) : (Jᵀ*J)*H = 1 := by
  have e := congrArg Matrix.transpose (show H*(Jᵀ*J) = 1 from h)
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_one,h.symm] at e
  exact e

def projector (J : Matrix U I ℝ) (H : Matrix I I ℝ) := J*H*Jᵀ

theorem Inverse.projection (h : Inverse J H) :
    (projector J H)ᵀ = projector J H ∧ projector J H * projector J H = projector J H := by
  constructor
  · rw [projector,transpose_mul,transpose_mul,transpose_transpose,h.symm,Matrix.mul_assoc]
  unfold projector
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (J*H) Jᵀ J,
    Matrix.mul_assoc J H (Jᵀ*J),show H*(Jᵀ*J) = 1 from h,Matrix.mul_one]

theorem Inverse.complement [DecidableEq U] (h : Inverse J H) :
    (1-projector J H)ᵀ*(1-projector J H) = 1-projector J H := by
  rw [transpose_sub,transpose_one,h.projection.1,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,h.projection.2,sub_self,sub_zero]

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.Inverse
#print axioms XuGap.SeedAnnulus.Inverse.symm
#print axioms XuGap.SeedAnnulus.Inverse.right
#print axioms XuGap.SeedAnnulus.projector
#print axioms XuGap.SeedAnnulus.Inverse.projection
#print axioms XuGap.SeedAnnulus.Inverse.complement
