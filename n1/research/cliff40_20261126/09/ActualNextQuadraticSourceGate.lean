import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ActualNextQuadraticSourceGate

/-- Regroup a truncated gauge gradient before taking any absolute norm. -/
theorem lex_cancellation {R : Type*} [Ring R] (E P M grad U rem : R)
    (hm : M=P*(grad+U+rem)) (hg : E*grad=0) :
    E*M=E*P*U+E*P*rem-E*(1-P)*grad := by
  rw [hm]
  calc
    E*(P*(grad+U+rem)) =
        E*P*U+E*P*rem-E*(1-P)*grad+E*grad := by noncomm_ring
    _ = _ := by rw [hg,add_zero]

/-- The scalar combined-covariance Woodbury identity, without inverting C. -/
theorem combined_covariance_left {R : Type*} [Ring R] (C J JT G H : R)
    (h : H+G*J*C*JT*H=G) :
    (1+C*JT*G*J)*(C-C*JT*H*J*C)=C := by
  calc
    (1+C*JT*G*J)*(C-C*JT*H*J*C)=
        C+C*JT*(G-(H+G*J*C*JT*H))*J*C := by noncomm_ring
    _ = _ := by rw [h,sub_self]; simp

/-- Two occurrences of the same single marked factor vanish. -/
theorem marked_cube {R : Type*} [Ring R] (T M : R)
    (h₀ : M*M=0) (h₁ : M*T*M=0) :
    (T+M)^3=T^3+T*T*M+T*M*T+M*T*T := by
  calc
    (T+M)^3=T^3+T*T*M+T*M*T+M*T*T+T*(M*M)+M*T*M+M*M*T+(M*M)*M := by noncomm_ring
    _= _ := by rw [h₀,h₁]; simp

theorem fixed_shared_sixteen : (2:ℕ)*9-1>16 ∧ (2:ℕ)*9>16 := by norm_num

theorem simultaneous_gates (AG CD AR CJ r : ℝ)
    (hg : 0 < AG) (hd : 0 < CD) (hr : 0 < AR) (hj : 0 < CJ)
    (h₁ : r^2 ≤ 1/(2*AG*CD))
    (h₂ : r^2 ≤ 1/(4*AR*AG*CJ^2)) :
    AG*CD*r^2 ≤ 1/2 ∧ AR*(2*AG)*CJ^2*r^2 ≤ 1/2 := by
  have ha := (le_div_iff₀ (show 0 < 2*AG*CD by positivity)).1 h₁
  have hb := (le_div_iff₀ (show 0 < 4*AR*AG*CJ^2 by positivity)).1 h₂
  constructor <;> nlinarith

#print axioms lex_cancellation
#print axioms combined_covariance_left
#print axioms marked_cube
#print axioms fixed_shared_sixteen
#print axioms simultaneous_gates

end ActualNextQuadraticSourceGate
