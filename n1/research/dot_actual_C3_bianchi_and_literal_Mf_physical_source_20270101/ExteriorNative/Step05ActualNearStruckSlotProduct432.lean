import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! Actual matching auxiliary cancellation, separate base near
and true derivative-struck slot majorants. Never raise a fixed
Gaussian derivative polynomial to the whole near-slot count. -/
noncomputable section
namespace XuGap.MagneticGrid
open scoped BigOperators
open Finset

theorem actualNearStruckSlotProduct432 {S:Type*}[Fintype S][DecidableEq S]
    (near struck:Finset S)(B:ℝ)(D:S→ℝ)(hB:1≤B)(hD:∀s,0≤D s):
    (∏s:S,if s∈struck then D s else if s∈near then B else 1)≤
      B^near.card*(∏s∈struck,D s):=by
  classical
  calc
    _≤∏s:S,(if s∈near then B else 1)*(if s∈struck then D s else 1):=by
      apply Finset.prod_le_prod
      · intro i _
        split <;> first | exact hD i | split <;> first | exact le_trans zero_le_one hB | exact zero_le_one
      · intro i _
        by_cases hs:i∈struck <;> by_cases hn:i∈near <;> simp [hs,hn]
        exact le_mul_of_one_le_left (hD i) hB
    _=_:=by
      rw [Finset.prod_mul_distrib]
      have hn:(∏s:S,if s∈near then B else 1)=B^near.card:=by
        rw [Finset.prod_ite]
        simp only [Finset.prod_const,one_pow,mul_one]
        congr 1
        congr 1
        ext s
        simp
      have hs:(∏s:S,if s∈struck then D s else 1)=∏s∈struck,D s:=by
        rw [Finset.prod_ite]
        simp
      rw [hn,hs]


end XuGap.MagneticGrid
#print axioms XuGap.MagneticGrid.actualNearStruckSlotProduct432

