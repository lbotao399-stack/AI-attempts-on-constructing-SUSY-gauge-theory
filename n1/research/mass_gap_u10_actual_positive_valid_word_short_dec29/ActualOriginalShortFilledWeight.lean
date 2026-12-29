import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring
namespace XuGap
/-- Original marked partition weight on level 0. The list of pairs
records (number of labels in source block, number of occupied cells).
Every original label occurs exactly once, every cell at least once.
The homogeneous product of original weights has no lost cell. -/
theorem actualShortFilledWeight (r Λ:ℝ) (hΛ:1≤Λ) (hr:0≤r)
    (blocks:List (Nat×Nat)) (k n:Nat)
    (hLabels:(blocks.map Prod.fst).sum=k*n)
    (hCells:n≤(blocks.map Prod.snd).sum):
    (r^k*Λ)^n≤(blocks.map (fun z=>r^z.1*Λ^z.2)).prod:=by
  have hprod:(blocks.map (fun z=>r^z.1*Λ^z.2)).prod=
      r^((blocks.map Prod.fst).sum)*Λ^((blocks.map Prod.snd).sum):=by
    clear hLabels hCells
    induction blocks with
    | nil=>simp
    | cons z blocks ih=>
      simp only [List.map_cons,List.sum_cons,List.prod_cons,ih,pow_add]
      ring
  rw [hprod,hLabels,mul_pow,←pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ hCells) (pow_nonneg hr _)
#print axioms actualShortFilledWeight
end XuGap
