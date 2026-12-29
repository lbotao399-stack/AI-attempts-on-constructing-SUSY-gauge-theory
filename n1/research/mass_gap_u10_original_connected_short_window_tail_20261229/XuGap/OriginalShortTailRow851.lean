import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace XuGap.NativeSchwartz
open scoped BigOperators
variable {ι:Type} [Fintype ι]
/-- One actual omitted line on the common cover: its original
2κ₀ decay pays output weight κ₀/2, then retains κ₀ for the
row sum and κ₀/2 to pay the marked long leg. -/
theorem originalShortTailRow851
    (κ₀ b C V:ℝ)(hκ:0≤κ₀)(hC:0≤C)
    (d:ι→ι→ℝ)(K:ι→ι→ℝ)
    (hDecay:∀ x y,K x y≤C*Real.exp (-(3*κ₀/2)*d x y))
    (hZero:∀ x y,d x y<b→K x y=0)
    (hRow:∀ x,∑ y,Real.exp (-κ₀*d x y)≤V):
    ∀ x,∑ y,K x y≤(C*Real.exp (-κ₀*b/2))*V:=by
  intro x
  have hp:∀ y,K x y≤(C*Real.exp (-κ₀*b/2))*Real.exp (-κ₀*d x y):=by
    intro y
    by_cases hd:d x y<b
    · rw [hZero x y hd]
      exact mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (Real.exp_nonneg _)
    · have hle:-(3*κ₀/2)*d x y≤ -κ₀*b/2+(-κ₀*d x y):=by
        have hh:=mul_nonneg hκ (sub_nonneg.mpr (le_of_not_gt hd))
        nlinarith
      calc
        _≤C*Real.exp (-(3*κ₀/2)*d x y):=hDecay x y
        _≤C*Real.exp (-κ₀*b/2+(-κ₀*d x y)):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hC
        _=_:=by rw [Real.exp_add,mul_assoc]
  calc
    _≤∑ y,(C*Real.exp (-κ₀*b/2))*Real.exp (-κ₀*d x y):=Finset.sum_le_sum (fun y _=>hp y)
    _=(C*Real.exp (-κ₀*b/2))*(∑ y,Real.exp (-κ₀*d x y)):=by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left (hRow x) (mul_nonneg hC (Real.exp_nonneg _))
#print axioms originalShortTailRow851
end XuGap.NativeSchwartz
