import XuGap.ActualOriginalShortHolonomyLogTail
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Abel
namespace XuGap
noncomputable section
open scoped Nat
/-- Actual exponential Taylor residual in the small good branch,
valid in a noncommutative matrix normed algebra. The factorial tail
coefficients are at most 1/2; the same geometric majorant suffices. -/
theorem actualShortLinkExpTail {R:Type} [NormedRing R] [NormedAlgebra ℂ R] [NormOneClass R]
    [CompleteSpace R] (u:R) (hu:‖u‖≤1/2):
    ‖NormedSpace.exp ℂ u-1-u‖≤‖u‖^2:=by
  let c:=fun n:Nat=>(((n+2).factorial:Nat):ℂ)⁻¹
  have hc(n:Nat):‖c n‖≤1/2:=by
    dsimp [c]
    rw [norm_inv,Complex.norm_natCast]
    have hf:2≤(n+2).factorial:=by
      rw [show n+2=(n+1)+1 by omega,Nat.factorial_succ]
      simpa only [mul_one] using Nat.mul_le_mul (show 2≤n+1+1 by omega) (show 1≤(n+1).factorial from Nat.factorial_pos _)
    have hp:0<((n+2).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (n+2)
    rw [one_div]
    exact (inv_le_inv₀ hp (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast hf)
  have htail:=actualShortHolonomyLogTail u (by linarith : ‖u‖<1) c hc
  have hsum:=NormedSpace.expSeries_summable' (𝕂:=ℂ) u
  have hEq:NormedSpace.exp ℂ u=1+u+∑' n:Nat,c n • u^(n+2):=by
    rw [NormedSpace.exp_eq_tsum]
    change (∑' n:Nat,((n.factorial:ℂ)⁻¹)•u^n)=_
    rw [←hsum.sum_add_tsum_nat_add 2]
    simp [c,Finset.sum_range_succ,Nat.factorial_succ]
  rw [hEq,show (1+u+∑' n:Nat,c n • u^(n+2))-1-u=∑' n:Nat,c n • u^(n+2) by abel]
  refine htail.trans ?_
  apply (div_le_iff₀ (by linarith : 0<2*(1-‖u‖))).mpr
  have hD:1≤2*(1-‖u‖):=by linarith
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hD (sq_nonneg ‖u‖)
#print axioms actualShortLinkExpTail
end
end XuGap
