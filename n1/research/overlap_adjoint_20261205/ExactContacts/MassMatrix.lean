import ExactContacts.Cayley
import ExactContacts.Gaussian
import XuGap.RealPolarity
import XuGap.EquationUnits

/-! # Chiral Hermiticity and the inverse in Majorana order -/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ}

variable {D F S : Op n} {m : ℝ}

/-- Identities used before taking the mass limit. -/
structure Resolvent (D F : Op n) (m : ℝ) : Prop where
  gw : star D * (1-D) + star (1-D) * D = 0
  chiral : star D * chir = chir * D
  skew : (charge * deformed D m)ᵀ = -(charge * deformed D m)
  inverse : deformed D m * F = 1

theorem sign_cross (s : star S = S) (t : S * S = 1)
    (d : D = (1/2 : ℂ) • (1 + chir * S)) :
    star D * (1-D) + star (1-D) * D = 0 := by
  have v : star (chir*S) * (chir*S) = 1 := by
    rw [star_mul,chir_star,s,← mul_assoc,mul_assoc S chir chir,chir_sq,mul_one,t]
  rw [d,star_sub,star_one,star_smul,show star (1/2 : ℂ) = 1/2 by norm_num,
    star_add,star_one]
  simp only [mul_sub,sub_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,
    add_mul,mul_add,v]
  module

theorem sign_chiral (s : star S = S) (d : D = (1/2 : ℂ) • (1 + chir * S)) :
    star D * chir = chir * D := by
  rw [d,star_smul,star_add,star_one,star_mul,chir_star,s,
    show star (1/2 : ℂ) = 1/2 by norm_num]
  simp only [Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,one_mul,mul_one,
    mul_assoc S chir chir,← mul_assoc chir chir S,chir_sq]

namespace Resolvent
variable (h : Resolvent D F m)
include h

theorem adjoint : star (deformed D m) * chir = chir * deformed D m := by
  rw [deformed,star_add,star_smul,Complex.star_def,Complex.conj_ofReal,star_sub,
    star_one,add_mul,Matrix.smul_mul,sub_mul,h.chiral,one_mul,mul_add,Matrix.mul_smul,
    mul_sub,mul_one]

theorem inverse_chiral : star F * chir = chir * F := by
  have z := congrArg star h.inverse
  rw [star_mul,star_one] at z
  calc
    _ = star F * (chir * (deformed D m * F)) := by rw [h.inverse,mul_one]
    _ = _ := by rw [← mul_assoc chir,← h.adjoint,← mul_assoc,← mul_assoc,z,one_mul]

theorem propagator : (F * -charge) * (charge * deformed D m) = 1 := by
  rw [← mul_assoc,mul_assoc F,charge_inverse,mul_one]
  exact Matrix.mul_eq_one_comm.mp h.inverse

theorem antisymmetric : (F * -charge)ᵀ = -(F * -charge) := by
  let A := charge * deformed D m
  let K := F * -charge
  have e : K * A = 1 := h.propagator
  have v := congrArg Matrix.transpose e
  rw [Matrix.transpose_mul,show Aᵀ = -A from h.skew,Matrix.transpose_one,neg_mul] at v
  change Kᵀ = -K
  calc
    _ = (K*A)*Kᵀ := by rw [e,one_mul]
    _ = -K := by rw [mul_assoc,neg_eq_iff_eq_neg.mp v,mul_neg,mul_one]

end Resolvent
end ExactContacts.Marked
