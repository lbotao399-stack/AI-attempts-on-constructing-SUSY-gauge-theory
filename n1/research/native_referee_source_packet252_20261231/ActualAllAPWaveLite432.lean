import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
namespace ActualAllAPWaveLite432
noncomputable section
open scoped BigOperators

variable {n : ℕ} [NeZero n]
def axisMode (q : ℂ) (x : Fin n) : ℂ := q^x.val
-- independent finite scalar leaf; explicit actual Fin increment.
theorem axisMode_advance (hN : 2≤n) (q : ℂ) (hq : q^n = -1) (x : Fin n) :
    (if x.val+1=n then (-1:ℂ) else 1)*axisMode q (x+1)=q*axisMode q x := by
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hx : x.val<n := x.isLt
  have hv : (x+1).val=(x.val+1)%n := by
    rw [Fin.val_add, show (1:Fin n).val=1 by simp [Nat.mod_eq_of_lt (show 1<n by omega)]]
  by_cases h : x.val+1=n
  · simp only [h,if_true,axisMode,hv,Nat.mod_self,pow_zero,mul_one]
    rw [←pow_succ',h,hq]
  · have hh : x.val+1<n := by omega
    simp only [h,if_false,axisMode,hv,Nat.mod_eq_of_lt hh,one_mul,pow_succ']
end
end ActualAllAPWaveLite432

#print axioms ActualAllAPWaveLite432.axisMode_advance
