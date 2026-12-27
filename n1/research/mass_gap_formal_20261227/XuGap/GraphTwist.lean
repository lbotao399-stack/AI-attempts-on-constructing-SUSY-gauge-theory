import XuGap.GraphAlgebra

/-!
# Parity twist and the two graded Jacobi identities
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {O : Type*} [Ring O] [Algebra ℂ O] {Γ Q A F B : O}

def twistVariation (Γ Q A : O) :=
  Complex.I • (Γ * gradedAction Q false A)

theorem first_jacobi (A Q F : O) (p : Bool) :
    gradedAction (gradedAction Q false A) p F =
      gradedAction Q p (gradedAction A false F) -
      gradedAction A false (gradedAction Q p F) := by
  cases p <;> simp only [gradedAction_even,gradedAction_odd] <;> noncomm_ring

theorem twist_commutes (p : Bool) (h : Commute A F)
    (k : Commute A (gradedAction Q p F))
    (z : Γ * F = if p then -(F * Γ) else F * Γ) :
    Commute (twistVariation Γ Q A) F := by
  have x := first_jacobi A Q F p
  have e : gradedAction (gradedAction Q false A) p F = 0 := by
    rw [x,gradedAction_even,h.eq,sub_self,map_zero,gradedAction_even,k.eq,sub_self,sub_self]
  have l : Γ * (gradedAction Q false A * F) = F * (Γ * gradedAction Q false A) := by
    cases p
    · rw [gradedAction_even] at e
      simp only [Bool.false_eq_true,if_false] at z
      rw [sub_eq_zero.mp e,← mul_assoc,z,mul_assoc]
    rw [gradedAction_odd] at e
    simp only [if_true] at z
    rw [eq_neg_of_add_eq_zero_left e,mul_neg,← mul_assoc,z,neg_mul,neg_neg,mul_assoc]
  show twistVariation Γ Q A * F = F * twistVariation Γ Q A
  rw [twistVariation,smul_mul_assoc,mul_smul_comm,mul_assoc,l]

theorem twist_cancel (h : Commute (twistVariation Γ Q A) B) (z : Commute Γ B)
    (w : Γ * Γ = 1) : Commute (gradedAction Q false A) B := by
  have e := h.eq
  rw [twistVariation,smul_mul_assoc,mul_smul_comm,smul_right_inj Complex.I_ne_zero] at e
  have q := congrArg (Γ * ·) e
  simp only [← mul_assoc,w,one_mul,z.eq] at q
  rw [mul_assoc B Γ Γ,w,mul_one] at q
  exact q

theorem second_jacobi (h : Commute (gradedAction Q false A) B)
    (d : Commute (gradedAction (Q*Q) false A) B) :
    gradedAction Q false A * gradedAction Q false B +
      gradedAction Q false B * gradedAction Q false A = 0 := by
  have e : gradedAction Q true (gradedAction Q false A) = gradedAction (Q*Q) false A := by
    rw [gradedAction_odd,gradedAction_even,gradedAction_even]
    noncomm_ring
  have j : gradedAction Q false A * gradedAction Q false B +
      gradedAction Q false B * gradedAction Q false A =
      gradedAction (gradedAction Q true (gradedAction Q false A)) false B -
        gradedAction Q true (gradedAction (gradedAction Q false A) false B) := by
    generalize gradedAction Q false A = Y
    simp only [gradedAction_even,gradedAction_odd]
    noncomm_ring
  rw [j,e,gradedAction_even,d.eq,sub_self,gradedAction_even,h.eq,sub_self,map_zero,sub_zero]

#print axioms XuGap.first_jacobi
#print axioms XuGap.twist_commutes
#print axioms XuGap.twist_cancel
#print axioms XuGap.second_jacobi

end XuGap
