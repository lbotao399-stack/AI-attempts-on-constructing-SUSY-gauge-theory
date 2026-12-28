import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
namespace XuGap.NativePairTerminalRoster947
noncomputable section
open scoped BigOperators
variable {I:Type*} [Fintype I]

/-- Pair (9) with a single same-F frame: the fixed profile roster
has total trace mass at least 3/2. Each exact normalized terminal
pair entry differs by e_i; one common positive scalar w includes
the compensated gauge weight, original stationary determinant
and original a_0^8 h^-4. No individual profile is selected
depending on the held field. -/
theorem terminal_roster_lower (r e K:I→ℝ) (w w0 ε:ℝ)
    (hw0:0≤w0) (hw:w0≤w) (hK:∀ i,K i=w*(r i+e i))
    (hr:3/2≤∑ i,r i) (he:∀ i,|e i|≤ε)
    (hsmall:(Fintype.card I:ℝ)*ε≤1/2):
    w0≤∑ i,K i:=by
  have hneg (i:I):-ε≤e i:=(abs_le.mp (he i)).1
  have hsum : -(Fintype.card I:ℝ)*ε≤∑ i,e i:=by
    calc
      _=∑ _i:I,-ε:=by simp [nsmul_eq_mul,mul_neg,neg_mul]
      _≤_:=Finset.sum_le_sum (fun i _=>hneg i)
  have h1:1≤∑ i,r i+∑ i,e i:=by linarith
  have hw':0≤w:=hw0.trans hw
  calc
    w0≤w:=hw
    _=w*1:=by rw [mul_one]
    _≤w*((∑ i,r i)+(∑ i,e i)):=mul_le_mul_of_nonneg_left h1 hw'
    _=∑ i,K i:=by simp only [hK, mul_add, Finset.sum_add_distrib, Finset.mul_sum]

end
end XuGap.NativePairTerminalRoster947
#print axioms XuGap.NativePairTerminalRoster947.terminal_roster_lower
