import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact identities for R110, not a formalization of Wilson–Majorana physics. -/
namespace D06.CurrentThermal110
/-- Ordered twice-substituted resolvent formula in a ring. -/
theorem twiceResolvent {R : Type*} [Ring R] (g h delta : R)
    (l : g = h-h*delta*g) (r : g = h-g*delta*h) :
    g = h-h*delta*h+h*delta*g*delta*h := by
  calc
    g = h-h*delta*g := l
    _ = h-h*delta*(h-g*delta*h) := by conv_lhs => rw [r]
    _ = _ := by noncomm_ring

theorem mixedExponents :
    (4:ℚ)-3-3+1/2= -3/2 ∧
    -(1/2:ℚ) - (3/5)*(1/12) = -11/20 ∧
    -(1:ℚ) + (3/5)*(3/4) = -11/20 ∧
    (1/3:ℚ)-4*(1/12)=0 := by norm_num

theorem thermalCore (β C J : ℝ) (hb : β > 0) (h : J ≤ C/β) :
    β*J ≤ C := by
  have H := (le_div_iff₀ hb).mp h
  linarith [mul_comm J β]

theorem noiseSplit (total core bad budget residual : ℝ)
    (hs : total = core + bad) (hc : core ≤ budget) (hb : bad ≤ residual) :
    total ≤ budget + residual := by linarith

#print axioms twiceResolvent
#print axioms mixedExponents
#print axioms thermalCore
#print axioms noiseSplit
end D06.CurrentThermal110
