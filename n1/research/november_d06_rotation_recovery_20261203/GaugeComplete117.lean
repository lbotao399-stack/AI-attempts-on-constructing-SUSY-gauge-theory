import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite supporting algebra for the original full gauge-only hard roster. -/
namespace D06R117GaugeComplete

theorem four_branch {R : Type*} [Ring R] (a b c d : R) :
    (a+b)*(c+d)=a*c+a*d+b*c+b*d := by noncomm_ring

theorem opposite_placement {R : Type*} [Ring R] (K L P Q C : R) :
    (-(K*P))*C*(-(Q*L))=K*(P*C*Q)*L := by noncomm_ring

theorem anchored_raw {R : Type*} [Ring R] (P Q M C : R)
    (h : M*C=Q*C-C*Q) :
    (P*(Q-M))*C=P*C*Q := by
  calc
    _=P*(Q*C-M*C) := by noncomm_ring
    _=_ := by rw [h]; noncomm_ring

theorem true_relative_contact {R : Type*} [Ring R] (A B D E : R)
    (h : B*E=E*B) :
    A*B*D*E-A*D*E*B=A*(B*D-D*B)*E := by
  calc
    _=A*B*D*E-(A*D)*(E*B) := by noncomm_ring
    _=A*B*D*E-A*D*B*E := by rw [← h]; noncomm_ring
    _=_ := by noncomm_ring

theorem mixed_scalar_psd (aa bb re im : ℝ) (_ha : 0≤aa) (_hb : 0≤bb)
    (h : re^2+im^2≤aa*bb) :
    re^2≤aa*bb ∧ im^2≤aa*bb := by
  constructor <;> nlinarith [sq_nonneg re, sq_nonneg im]

theorem two_bin_cauchy (a b c d : ℝ) :
    (a*c+b*d)^2≤(a^2+b^2)*(c^2+d^2) := by
  nlinarith [sq_nonneg (a*d-b*c)]

#print axioms four_branch
#print axioms opposite_placement
#print axioms anchored_raw
#print axioms true_relative_contact
#print axioms mixed_scalar_psd
#print axioms two_bin_cauchy
end D06R117GaugeComplete
