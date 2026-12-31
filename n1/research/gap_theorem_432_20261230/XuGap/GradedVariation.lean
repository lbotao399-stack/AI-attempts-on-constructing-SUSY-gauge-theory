import MassGapBootstrap
import XuGap.Superalgebra

/-!
# Supersymmetry variations on a common domain, Xu §§3–4

For a smooth compact smearing, both orders of each product act on the
same invariant domain. The Boolean argument is the parity of the operand.
Use the physical charges in the first variation, the rotated ones in
descent. No adjoint relation is imposed on the rotated pair.
-/

noncomputable section

namespace XuGap

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The action of an odd charge on an operator of the indicated parity. -/
def gradedAction (A : R) (odd : Bool) : Module.End ℂ R :=
  if odd then LinearMap.mulLeft ℂ A + LinearMap.mulRight ℂ A
  else LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A

theorem gradedAction_even (A X : R) : gradedAction A false X = A * X - X * A := rfl

theorem gradedAction_odd (A X : R) : gradedAction A true X = A * X + X * A := rfl

theorem gradedAction_product (A X Y : R) (p t : Bool) :
    gradedAction A (p ^^ t) (X * Y) =
    gradedAction A p X * Y + (if p then -X else X) * gradedAction A t Y := by
  cases p <;> cases t <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
      gradedAction_even, gradedAction_odd, Bool.false_eq_true, if_false, if_true] <;>
    noncomm_ring

theorem gradedAction_pair (A B X : R) (p : Bool) :
    gradedAction A (!p) (gradedAction B p X) +
      gradedAction B (!p) (gradedAction A p X) =
    gradedAction (A * B + B * A) false X := by
  cases p <;> simp only [Bool.not_true, Bool.not_false, gradedAction_even,
    gradedAction_odd] <;> noncomm_ring

theorem gradedAction_scalar (A X : R) (p : Bool) (z : ℂ) :
    gradedAction (z • A) p X = z • gradedAction A p X := by
  cases p <;> simp only [gradedAction_even, gradedAction_odd, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub]

theorem gradedAction_commute (A B X : R) (h : Commute A B) (p : Bool) :
    gradedAction A false (gradedAction B p X) =
      gradedAction B p (gradedAction A false X) := by
  have h₁ : A * (B * X) = B * (A * X) := by rw [← mul_assoc, h.eq, mul_assoc]
  cases p <;> simp only [gradedAction_even,
    gradedAction_odd, sub_mul, mul_sub, add_mul, mul_add, mul_assoc, h₁, h.eq] <;> abel

/-- Xu's common descent factor exp(iπ/4). -/
def descentPhase : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

theorem descentPhase_sq : descentPhase * descentPhase = Complex.I := by
  rw [descentPhase, ← Complex.exp_add, show (Real.pi : ℂ) / 4 * Complex.I +
      Real.pi / 4 * Complex.I = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]

/-- Both types of odd variations get the same phase. -/
def rotatedAction (A : R) (p : Bool) : Module.End ℂ R :=
  descentPhase • gradedAction A p

/-- The derivative acts by i[P, X] in the Hermitian convention. -/
def translationAction (P : R) : Module.End ℂ R :=
  Complex.I • gradedAction P false

theorem rotatedAction_pair (A B X : R) (p : Bool) :
    rotatedAction A (!p) (rotatedAction B p X) +
      rotatedAction B (!p) (rotatedAction A p X) =
    translationAction (A * B + B * A) X := by
  simp only [rotatedAction, translationAction, LinearMap.smul_apply, map_smul,
    smul_smul, descentPhase_sq, ← smul_add, gradedAction_pair]

theorem rotatedAction_zero (A B X : R) (p : Bool) (h : A * B + B * A = 0) :
    rotatedAction A (!p) (rotatedAction B p X) +
      rotatedAction B (!p) (rotatedAction A p X) = 0 := by
  rw [rotatedAction_pair, h]
  simp only [translationAction, LinearMap.smul_apply, gradedAction_even, zero_mul,
    mul_zero, sub_zero, smul_zero]

theorem rotatedAction_square (A X : R) (p : Bool) (h : A * A + A * A = 0) :
    rotatedAction A (!p) (rotatedAction A p X) = 0 := by
  have e := rotatedAction_zero A A X p h
  rw [← two_smul ℂ] at e
  exact (smul_eq_zero.mp e).resolve_left two_ne_zero

theorem rotatedAction_translation (A P X : R) (p : Bool) (h : Commute P A) :
    rotatedAction A p (translationAction P X) =
      translationAction P (rotatedAction A p X) := by
  simp only [translationAction, rotatedAction, LinearMap.smul_apply, map_smul,
    gradedAction_commute P A X h p]
  exact smul_comm _ _ _

theorem translationAction_pair (A B X : R) (h : Commute A B) :
    translationAction A (translationAction B X) =
      translationAction B (translationAction A X) := by
  simp only [translationAction, LinearMap.smul_apply, map_smul, gradedAction_commute A B X h]

theorem rotatedAction_one (A : R) : rotatedAction A false 1 = 0 := by
  simp only [rotatedAction, LinearMap.smul_apply, gradedAction_even,
    mul_one, one_mul, sub_self, smul_zero]

theorem translationAction_one (P : R) : translationAction P 1 = 0 := by
  simp only [translationAction, LinearMap.smul_apply, gradedAction_even,
    mul_one, one_mul, sub_self, smul_zero]

end XuGap
