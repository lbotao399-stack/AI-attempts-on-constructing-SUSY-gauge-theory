import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MaskedWardCommonPatchOrderedJets

/-- The actual score splits into the deterministic and centered trace terms;
no commutation or random-mean cancellation is used. -/
theorem centered_score {R : Type*} [Ring R] (E Q : R) :
    (E-1)*Q = (E-1)+(E-1)*(Q-1) := by
  rw [mul_sub, mul_one, add_comm (E-1)]
  exact (sub_add_cancel _ _).symm

/-- The scaled first score is subpower if the target direction and
actual mismatch each have one epsilon factor. -/
theorem scaled_score (e v s R : ℝ) (he : 0 < e) :
    (e^2)⁻¹*(e*v)*(e*s+e*R)=v*(s+R) := by
  have hz : e ≠ 0 := he.ne'
  field_simp

/-- Exact second ordered squarefree coefficient of a normalized quotient,
including all source-zero denominator contacts. -/
theorem normalized_second (n0 n1 n2 n12 d1 d2 d12 q0 q1 q2 q12 : ℝ)
    (h0 : q0=n0) (h1 : q1+q0*d1=n1) (h2 : q2+q0*d2=n2)
    (h12 : q12+q1*d2+q2*d1+q0*d12=n12) :
    q12 = n12-n1*d2-n2*d1+2*n0*d1*d2-n0*d12 := by
  have hh1 : q1=n1-q0*d1 := by linarith
  have hh2 : q2=n2-q0*d2 := by linarith
  rw [hh1,hh2,h0] at h12
  linarith

/-- Relative denominator bound on the local proof tube. The real-valued
finite reduction mirrors the norm/triangle estimate in the analytic proof. -/
theorem relative_denominator (d : ℝ) (h : |d-1| ≤ 1/4) :
    3/4 ≤ d := by
  have hl := (abs_le.mp h).1
  linarith

/-- Frozen gate compensation is inserted once, even when gate is zero. -/
theorem frozen_compensator (F Q C T g : ℝ) :
    Q+(1-g)*(F-Q)+g*(T-Q) =
      C+(1-g)*(F-Q)+g*(T-Q)+(Q-C) := by ring

/-- Exact numerator restoration after the common reference has been extracted. -/
theorem numerator_restoration (N Z C R : ℝ) (hZ : Z ≠ 0)
    (h : N=C*Z+R) :
    N/Z=C+R/Z := by
  rw [h, add_div, mul_div_cancel_right₀ _ hZ]

/-- Exponent invoice in hundredths: a quarter-power interpolation loss
still lies strictly below the original target. -/
theorem interpolation_margin : ((-182:Int)+25)=-157 ∧ ((-157:Int)< -110) := by decide

#print axioms centered_score
#print axioms scaled_score
#print axioms normalized_second
#print axioms relative_denominator
#print axioms frozen_compensator
#print axioms numerator_restoration
#print axioms interpolation_margin
end MaskedWardCommonPatchOrderedJets
