import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Finite scalar reductions for next_pin_at_twisted_zero.md.
Issue #138 / C15, actual input c314346715d8feaee109cced66676fe5bbecacf8.
The hand proof supplies the actual Q, reference energy, fixed-target RMS,
and accretive norm input; no assertion of a complete lattice gauge proof.
-/
namespace NextPinAtTwistedZero

theorem transported_constant (a : ℝ) :
    (1/9:ℝ)*(81*(1/9:ℝ)*a)=a := by ring

theorem energy_comparison (d e a v : ℝ)
    (hd : 0 ≤ d) (ha : a ≤ 9*e) (hv : v ≤ 32*d+2*a) :
    v ≤ 36*(d+e/2) := by linarith only [hd,ha,hv]

theorem reference_pin_gap (d e q v h : ℝ)
    (hq : 0 ≤ q) (he : e ≤ 12*d)
    (hp : v ≤ q+27*e) (hh : d+q ≤ h) :
    v/324 ≤ h := by linarith only [hq,he,hp,hh]

theorem shift_budget (sig m err : ℝ)
    (herr : err ≤ 562464*sig + 17496*m)
    (hbudget : 562464*sig+17496*m ≤ 1/648) :
    1/648 ≤ 1/324 - err := by linarith only [herr,hbudget]

theorem explicit_neighborhood (sig m : ℝ)
    (hs : sig ≤ 1/728953344) (hm : m ≤ 1/22674816) :
    1/648 ≤ 1/324-562464*sig-17496*m := by
  linarith only [hs,hm]

theorem crossing_bracket_gap (sig x xplus : ℝ)
    (hx : x ≤ xplus)
    (hb : 562464*sig+17496*xplus ≤ 1/648) :
    1/648 ≤ 1/324-562464*sig-17496*x := by linarith only [hx,hb]

theorem numeric_constants :
    (1/(4*3*27):ℚ)=1/324 ∧
    (3*(8/(1/108)+16/(1/108)^2):ℚ)=562464 ∧
    (3/(2*(1/108)^2):ℚ)=17496 ∧
    ((4+2268)^2+(2+4*2268)^2/2:ℚ)=46330722 := by norm_num

#print axioms transported_constant
#print axioms energy_comparison
#print axioms reference_pin_gap
#print axioms shift_budget
#print axioms explicit_neighborhood
#print axioms crossing_bracket_gap
#print axioms numeric_constants
end NextPinAtTwistedZero
