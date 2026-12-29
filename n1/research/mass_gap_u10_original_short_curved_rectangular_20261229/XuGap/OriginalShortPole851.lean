import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {J:Type} [Fintype J]
/-- Same Euclidean bilinear dot used in original Spin history(6), no
Hermitian conjugate in the removable-pole algebra. -/
def originalShortPoleDot851 {K:Type} [CommRing K] (u v:J→K):K:=∑ j,u j*v j
variable {K:Type} [Field K]
 (A D W:K)(u d:J→K)
def originalShortPoleDenom851:K:=D*(1+originalShortPoleDot851 u u)+2*A*originalShortPoleDot851 d u+A^2*W
def originalShortPoleVector851 (j:J):K:=u j+A*d j/D
/-- Original actual d·d=D(ω−k) removes the principal pole in the
same denominator, exactly over real or complex momenta. -/
theorem originalShortPoleDenom_eq851 (hD:D≠0)(hd:originalShortPoleDot851 d d=D*W):
    originalShortPoleDenom851 A D W u d = D*(1+originalShortPoleDot851 (originalShortPoleVector851 A D u d) (originalShortPoleVector851 A D u d)):=by
  have hdot:originalShortPoleDot851 u d=originalShortPoleDot851 d u:=by
    unfold originalShortPoleDot851
    apply Finset.sum_congr rfl
    intro j hj;ring
  unfold originalShortPoleDenom851 originalShortPoleDot851 at *
  unfold originalShortPoleVector851
  simp only [add_mul,mul_add,Finset.sum_add_distrib]
  have h1:(∑ j,u j*(A*d j/D))=A/D*∑ j,d j*u j:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj;ring
  have h2:(∑ j,A*d j/D*u j)=A/D*∑ j,d j*u j:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj;ring
  have h3:(∑ j,A*d j/D*(A*d j/D))=(A/D)^2*∑ j,d j*d j:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj;ring
  rw [h1,h2,h3,hd]
  field_simp
  ring
/-- Reciprocal and vector numerator of original Bands(5), retaining
both smooth numerators rather than evaluating a pole at p=0. -/
theorem originalShortPoleReciprocal851 (hD:D≠0)(hd:originalShortPoleDot851 d d=D*W)
    (hN:originalShortPoleDenom851 A D W u d≠0):
    1/(1+originalShortPoleDot851 (originalShortPoleVector851 A D u d) (originalShortPoleVector851 A D u d))=
      D/originalShortPoleDenom851 A D W u d:=by
  rw [originalShortPoleDenom_eq851 A D W u d hD hd] at hN ⊢
  have hn:1+originalShortPoleDot851 (originalShortPoleVector851 A D u d) (originalShortPoleVector851 A D u d)≠0:=
    (mul_ne_zero_iff.mp hN).2
  field_simp
/-- Componentwise smooth numerator formula. -/
theorem originalShortPoleComponent851 (j:J)(hD:D≠0)(hd:originalShortPoleDot851 d d=D*W)
    (hN:originalShortPoleDenom851 A D W u d≠0):
    originalShortPoleVector851 A D u d j/(1+originalShortPoleDot851 (originalShortPoleVector851 A D u d) (originalShortPoleVector851 A D u d))=
      (D*u j+A*d j)/originalShortPoleDenom851 A D W u d:=by
  rw [originalShortPoleDenom_eq851 A D W u d hD hd] at hN ⊢
  have hn:1+originalShortPoleDot851 (originalShortPoleVector851 A D u d) (originalShortPoleVector851 A D u d)≠0:=
    (mul_ne_zero_iff.mp hN).2
  unfold originalShortPoleVector851
  field_simp
  ring
#print axioms originalShortPoleDenom_eq851
#print axioms originalShortPoleReciprocal851
#print axioms originalShortPoleComponent851
end
end XuGap.NativeSchwartz
