import GroupedPaths.LiftInverse

/-! Rectangular inverse on the projected range. The second defect kills the actual residual in the source space. No rank equality, Gram inverse or invertibility of the unprojected transfer is assumed. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω I J : Type} {α : ℝ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable (A : Matrix J I ℂ) (P : Matrix I I ℂ) (D : Matrix I J ℂ) (C : Matrix I J ℂ)

theorem projected_left (hP : P*P = P) (hA : A*P = A) (hC : P*C = C)
    (hR : A*C = 1) (F : Matrix I I ℂ) (hF : F*(1-(P-D*A)) = 1) : C*A = P := by
  have hx : (1-(P-D*A))*(P-C*A) = 0 := by
    rw [sub_mul, one_mul, sub_mul, Matrix.mul_sub, hP, ← Matrix.mul_assoc P C,
      hC, Matrix.mul_sub, Matrix.mul_assoc D A P, hA, ← Matrix.mul_assoc (D*A),
      Matrix.mul_assoc D A C, hR, Matrix.mul_one, sub_self, sub_zero, sub_self]
  have hz := congrArg (fun z => F*z) hx
  rw [← Matrix.mul_assoc, hF, Matrix.one_mul, Matrix.mul_zero] at hz
  exact (sub_eq_zero.mp hz).symm

omit [DecidableEq I] [DecidableEq J] in
theorem projected_correction {K : Type} (U : Matrix J K ℂ) (W : Matrix I K ℂ)
    (hl : C*A = P) : C*U - W = (P*W - W) + C*(U-A*W) := by
  rw [Matrix.mul_sub, ← Matrix.mul_assoc C A, hl]
  abel

omit [DecidableEq I] in
theorem projected_resolves (hP : P*P = P) (hA : A*P = A)
    (G : Matrix J J ℂ) (hG : (1-(1-A*D))*G = 1) :
    P*(P*D*G) = P*D*G ∧ A*(P*D*G) = 1 := by
  constructor
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
  · rw [sub_sub_cancel] at hG
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, hG]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.projected_left
#print axioms XuGap.GroupedPaths.projected_correction
#print axioms XuGap.GroupedPaths.projected_resolves
