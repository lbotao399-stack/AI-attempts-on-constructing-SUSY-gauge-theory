import EbWClaim
import OsForm

/-! Addition and scaling in the kernel, including the sesquilinear norms. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory FieldReconstruction OsReflection InsertionEstimate
namespace WordEstimate
variable {I : Type}

theorem kernel_add (K J : I → I → ℂ) (x y : I →₀ ℂ) :
    form (K+J) x y = form K x y + form J x y := by
  simp only [form,Pi.add_apply,mul_add,Finsupp.sum_add]

theorem kernel_smul (K : I → I → ℂ) (c : ℂ) (x y : I →₀ ℂ) :
    form (c • K) x y = c * form K x y := by
  simp only [form,Pi.smul_apply,smul_eq_mul,Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro i _
  apply Finsupp.sum_congr
  intro j _
  ring

theorem sub_left (K : I → I → ℂ) (x y z : I →₀ ℂ) :
    form K (x-y) z = form K x z - form K y z := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ y,add_left,smul_left,map_neg,map_one,neg_one_mul,
    sub_eq_add_neg]

theorem sub_right (K : I → I → ℂ) (x y z : I →₀ ℂ) :
    form K x (y-z) = form K x y - form K x z := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ z,add_right,smul_right,neg_one_mul,sub_eq_add_neg]

#print axioms WordEstimate.kernel_add
#print axioms WordEstimate.kernel_smul
#print axioms WordEstimate.sub_left
#print axioms WordEstimate.sub_right
end WordEstimate
