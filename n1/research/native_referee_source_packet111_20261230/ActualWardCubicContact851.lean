import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

noncomputable section
open scoped BigOperators Matrix
open Matrix

namespace ActualWardCubicContact851
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Three field-ordered slots with the actual universal skew contact K:
(i,j), (i,k), (j,k) have signs +,-,+. -/
def contact (K M : Matrix n n ℂ) (v:n→ℂ) (i:n) : ℂ :=
  (1/2:ℂ)*∑ j,∑ k,M j k*(K i j*v k-K i k*v j+K j k*v i)

omit [DecidableEq n] in
theorem contact_expand (K M:Matrix n n ℂ)(v:n→ℂ)(i:n)
    (hM:∀j k,M j k=-(M k j))(hK:∀j k,K j k=-(K k j)) :
    contact K M v i = ((K*M)*ᵥv) i - (1/2:ℂ)*Matrix.trace (M*K)*v i := by
  let a : ℂ := ∑ j,∑ k,M j k*(K i j*v k)
  let b : ℂ := ∑ j,∑ k,M j k*(K i k*v j)
  let c : ℂ := ∑ j,∑ k,M j k*(K j k*v i)
  have hb : b = -a := by
    unfold b a
    rw [Finset.sum_comm]
    simp only [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    rw [hM k j]
    ring
  have ha:a=((K*M)*ᵥv) i:=by
    unfold a
    rw [Matrix.mulVec,dotProduct,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hc:c=-(Matrix.trace (M*K))*v i:=by
    unfold c Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, ←Finset.sum_neg_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    rw [hK j k]
    ring
  unfold contact
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  change (1/2:ℂ)*a-(1/2:ℂ)*b+(1/2:ℂ)*c=_
  rw [hb,ha,hc]
  ring

theorem exactWardContact (K C D:Matrix n n ℂ)(v:n→ℂ)(i:n)
    (hKC:K*C=(-1:Matrix n n ℂ))
    (hM:∀j k,(C*D) j k=-((C*D) k j))
    (hK:∀j k,K j k=-(K k j)) :
    contact K (C*D) v i = (1/2:ℂ)*Matrix.trace D*v i-(D*ᵥv) i:=by
  rw [contact_expand K (C*D) v i hM hK]
  have hk:K*(C*D)= -D:=by rw [←Matrix.mul_assoc,hKC,neg_mul,one_mul]
  have ht:Matrix.trace ((C*D)*K)= -Matrix.trace D:=by
    rw [Matrix.trace_mul_comm,hk,Matrix.trace_neg]
  rw [hk,ht,Matrix.neg_mulVec]
  simp only [Pi.neg_apply]
  ring

#print axioms contact_expand
#print axioms exactWardContact
end ActualWardCubicContact851
