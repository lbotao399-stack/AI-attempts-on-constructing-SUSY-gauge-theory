import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace DualFrame106

/-- One component of the mixed redundant cross-product frame.
The complete six scalar contractions, not an orthonormal choice, are used. -/
theorem mixedCrossDiagonal {I J : Type*} [Fintype I] [Fintype J]
    (a b A B : J → ℝ) (c d C D : I → ℝ)
    (ha : ∑ j, a j*A j = 1) (hb : ∑ j, b j*B j = 1)
    (hc : ∑ i, c i*C i = 1) (hd : ∑ i, d i*D i = 1)
    (hcd : ∑ i, c i*D i = 0) (hdc : ∑ i, d i*C i = 0) :
    ∑ j, ∑ i, (a j*d i-b j*c i)*(A j*D i-B j*C i)=2 := by
  calc
    _ = ∑ j, ((a j*A j)*(∑ i,d i*D i) -(a j*B j)*(∑ i,d i*C i)
             -(b j*A j)*(∑ i,c i*D i)+(b j*B j)*(∑ i,c i*C i)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [hc,hd,hcd,hdc,mul_one,mul_zero,sub_zero,Finset.sum_add_distrib,ha,hb]
      norm_num

/-- Component identity (A×v)×B = v(A·B)−A(v·B), needed to
retain and then sum the active direction derivative. -/
theorem tripleCrossFirst (a b c x y z u v w : ℝ) :
    (c*x-a*z)*w-(a*y-b*x)*v =
      x*(a*u+b*v+c*w)-a*(x*u+y*v+z*w) := by ring

theorem dualDriftScalar (a b c d : ℝ) (h1 : a+b=0) (h2 : c+d=0) :
    (a+b)-(c+d)=0 := by rw [h1,h2,sub_zero]

#print axioms mixedCrossDiagonal
#print axioms tripleCrossFirst
#print axioms dualDriftScalar
end DualFrame106
