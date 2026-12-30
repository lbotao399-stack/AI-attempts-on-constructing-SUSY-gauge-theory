import OriginalActualNativeGaugeLogJet851
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option maxRecDepth 8000
set_option maxHeartbeats 600000
namespace XuGap.ActualFrameFlatHessian851
open scoped BigOperators Matrix
open Finset Matrix
noncomputable section
variable {S C A : Type} [Fintype S] [Fintype C] [Fintype A] [DecidableEq A]

/-- The exact pair differences in the original ordered, all-pair
frame objective. This identity sums both orientations and the true
normalized p0 factor; no coarse operator norm substitute. -/
theorem pairDifferenceSum (u v:S→ℝ) :
    (∑ x,∑ y,(u x-u y)*(v x-v y)) =
      2*(Fintype.card S:ℝ)*(∑ x,u x*v x)-2*(∑ x,u x)*(∑ x,v x) := by
  classical
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun x y=>u y*v y)]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  ring

/-- Actual shared mean-zero color coordinate list, including each
true site and native color. Orthogonality and centering concern the
same finite physical frame, not an independent Hessian. -/
def pairHessian (B:S→A→C→ℝ) : Matrix A A ℝ :=
  fun a b=>(∑ c,∑ x,∑ y,(B x a c-B y a c)*(B x b c-B y b c))/
    (Fintype.card S:ℝ)^2

omit [Fintype A] in
theorem centeredPairHessian (B:S→A→C→ℝ)
    (hcard:0<Fintype.card S)
    (hcenter:∀ a c,∑ x,B x a c=0)
    (horth:∀ a b,∑ c,∑ x,B x a c*B x b c=if a=b then 1 else 0) :
    pairHessian B=((2/(Fintype.card S:ℝ)) • (1:Matrix A A ℝ)) := by
  classical
  ext a b
  simp only [pairHessian,pairDifferenceSum,hcenter,mul_zero,sub_zero,←sum_mul,←mul_sum]
  rw [horth]
  have h0:(Fintype.card S:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hcard)
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split
  · field_simp
    ring
  · field_simp

/-- Invert the true flat mean-zero physical Hessian explicitly.
There is no totalized inverse of a potentially singular frame
matrix: the identity is witnessed by two nonzero scalars. -/
theorem centeredPairHessian_inverse (B:S→A→C→ℝ)
    (hcard:0<Fintype.card S)
    (hcenter:∀ a c,∑ x,B x a c=0)
    (horth:∀ a b,∑ c,∑ x,B x a c*B x b c=if a=b then 1 else 0) :
    (pairHessian B)⁻¹=(((Fintype.card S:ℝ)/2) • (1:Matrix A A ℝ)) := by
  rw [centeredPairHessian B hcard hcenter horth]
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_smul_comm,Matrix.one_mul]
  have hh:((Fintype.card S:ℝ)/2)*(2/(Fintype.card S:ℝ))=1:=by
    field_simp
  rw [hh,one_smul]

end
end XuGap.ActualFrameFlatHessian851
#print axioms XuGap.ActualFrameFlatHessian851.pairDifferenceSum
#print axioms XuGap.ActualFrameFlatHessian851.centeredPairHessian
#print axioms XuGap.ActualFrameFlatHessian851.centeredPairHessian_inverse
