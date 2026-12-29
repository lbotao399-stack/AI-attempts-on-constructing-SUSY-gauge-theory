import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-!
The bare matrix order and the coefficient identities in Chirality §§1–2.
The noncommutative part works in any unital ring with central mass m.
-/
namespace Overlap.Residual

section
variable {A : Type*} [Ring A]

def sea (D m : A) : A := D + m*(1-D)
def centered (D R : A) : A := (1-D)*R

theorem bare_order (D Γ m : A) (central : ∀ z : A, z*m = m*z)
    (gw : (1-D)*Γ*D + D*Γ*(1-D) = 0) :
    (1-D)*Γ*sea D m + sea D m*Γ*(1-D) =
      m*((1-D)*Γ*(1-D)) + m*((1-D)*Γ*(1-D)) := by
  unfold sea
  rw [mul_add, add_mul D, add_mul, ← mul_assoc ((1-D)*Γ) m, central ((1-D)*Γ)]
  calc
    _ = ((1-D)*Γ*D + D*Γ*(1-D)) +
        (m*((1-D)*Γ*(1-D)) + m*((1-D)*Γ*(1-D))) := by noncomm_ring
    _ = _ := by rw [gw, zero_add]

theorem raw_centered (D m R : A) (right : sea D m * R = 1) :
    R = 1 + (1-m)*centered D R := by
  unfold centered
  conv_rhs => lhs; rw [← right]
  unfold sea
  noncomm_ring

theorem inverse_commutes (D m R : A) (central : ∀ z : A, z*m = m*z)
    (left : R * sea D m = 1) (right : sea D m * R = 1) :
    R*(1-D) = centered D R := by
  have hh : (1-D)*sea D m = sea D m*(1-D) := by
    unfold sea
    rw [mul_add, ← mul_assoc (1-D) m, central (1-D)]
    noncomm_ring
  calc
    R*(1-D) = R*((1-D)*(sea D m*R)) := by rw [right, mul_one]
    _ = R*((sea D m*(1-D))*R) := by rw [← mul_assoc (1-D), hh]
    _ = (R*sea D m)*((1-D)*R) := by simp only [mul_assoc]
    _ = _ := by rw [left, one_mul]; rfl

theorem axial_two_ends (D Γ m R : A) (central : ∀ z : A, z*m = m*z)
    (left : R * sea D m = 1) (right : sea D m * R = 1)
    (gw : (1-D)*Γ*D + D*Γ*(1-D) = 0) :
    Γ*centered D R + centered D R*Γ =
      m*(centered D R * Γ * centered D R) + m*(centered D R * Γ * centered D R) := by
  have comm := inverse_commutes D m R central left right
  have h := congrArg (fun z => R*z*R) (bare_order D Γ m central gw)
  simp only [mul_add, add_mul, ← mul_assoc] at h
  rw [left, one_mul, comm] at h
  have h₁ : centered D R * Γ * sea D m * R = centered D R * Γ := by
    rw [mul_assoc (centered D R * Γ), right, mul_one]
  rw [h₁, central R, mul_assoc m R, comm] at h
  unfold centered at *
  simp only [mul_assoc] at h ⊢
  exact (add_comm _ _).trans h

end

theorem count_charge (q plus minus ν : ℤ)
    (selection : q + 2*plus - 2*minus = ν) : 2*(plus-minus) = ν-q := by
  rw [← selection]
  ring

theorem explicit_breaking (m g ind q a deriv : ℝ) (mass : m ≠ 1)
    (jacobian : g+a = ind) (source : (1-m)*g = q) (variation : deriv = ind-q) :
    a = deriv - m/(1-m)*q := by
  have hn : 1-m ≠ 0 := sub_ne_zero.mpr (Ne.symm mass)
  rw [variation, ← jacobian, ← source]
  field_simp
  ring

#print axioms Overlap.Residual.sea
#print axioms Overlap.Residual.centered
#print axioms Overlap.Residual.bare_order
#print axioms Overlap.Residual.raw_centered
#print axioms Overlap.Residual.inverse_commutes
#print axioms Overlap.Residual.axial_two_ends
#print axioms Overlap.Residual.count_charge
#print axioms Overlap.Residual.explicit_breaking

end Overlap.Residual
