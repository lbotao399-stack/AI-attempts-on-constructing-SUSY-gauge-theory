import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
/-- Reindex the same finite numbered coefficient roster along a literal
coordinate equivalence. Summability of each original column is retained. -/
theorem rawTopNativeGenericWeightedFiniteTensor432 {A B J:Type}[Fintype J]
    (e:A≃B)(w:B→ℝ)(hw:∀n,0≤w n)(K:A→J→ℝ)(P:J→Prop)[DecidablePred P]
    (hK:∀j,Summable (fun z=>w (e z)*|K z j|)):
    Summable (fun n:B=>w n*|∑j:J,if P j then K (e.symm n) j else 0|):=by
  have hc(j:J):Summable (fun n:B=>w n*|if P j then K (e.symm n) j else 0|):=by
    by_cases h:P j
    · simp only [if_pos h]
      have hs:Summable (fun n:B=>w (e (e.symm n))*|K (e.symm n) j|):=(hK j).comp_injective e.symm.injective
      simpa only [Equiv.apply_symm_apply] using hs
    · simp only [if_neg h,abs_zero,mul_zero]
      exact summable_zero
  have hS:Summable (fun n:B=>∑j:J,w n*|if P j then K (e.symm n) j else 0|):=
    (hasSum_sum (s:=Finset.univ) (fun j _=>(hc j).hasSum)).summable
  apply Summable.of_nonneg_of_le (fun n=>mul_nonneg (hw n) (abs_nonneg _)) _ hS
  intro n
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hw n)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGenericWeightedFiniteTensor432
