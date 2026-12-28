import XuGap.ContinuumDomain
noncomputable section
namespace XuGap
variable {D : Type*} [AddCommGroup D] [Module ℂ D]

theorem actualEvenProduct_commute (A B W : Module.End ℂ D) (s : ℂ) (hs : s*s=1)
    (hA : A*W=s • (W*A)) (hB : B*W=s • (W*B)) :
    Commute (A*B) W := by
  show (A*B)*W=W*(A*B)
  rw [mul_assoc,hB,mul_smul_comm,← mul_assoc,hA,smul_mul_assoc,smul_smul,hs,one_smul,mul_assoc]

theorem actualCenteredProduct_commute (A B W : Module.End ℂ D) (s c : ℂ) (hs : s*s=1)
    (hA : A*W=s • (W*A)) (hB : B*W=s • (W*B)) :
    Commute (A*B-c • 1) W := by
  exact (actualEvenProduct_commute A B W s hs hA hB).sub_left ((Commute.one_left W).smul_left c)

#print axioms XuGap.actualEvenProduct_commute
#print axioms XuGap.actualCenteredProduct_commute
end XuGap
