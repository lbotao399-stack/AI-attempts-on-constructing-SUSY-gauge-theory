import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Convert genuine rooted exponential weight to the same numbered
external label pinned weight. Triangle inequality alone gives
the explicit (k+1) reserve, no translation invariance assumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {X:Type}[PseudoMetricSpace X]

theorem rawTopNativePinnedRootWeight432{k:ℕ}(x:Fin k→X)(r:X)(s:Fin k)(ρ:ℝ)(hρ:0≤ρ):
    ∏t:Fin k,Real.exp (ρ*dist (x s) (x t))≤
      ∏t:Fin k,Real.exp (((k:ℝ)+1)*ρ*dist r (x t)):=by
  classical
  let D:=fun t:Fin k=>dist r (x t)
  have hD(t:Fin k):0≤D t:=dist_nonneg
  have hsingle:D s≤∑t:Fin k,D t:=Finset.single_le_sum (fun _ _=>dist_nonneg) (Finset.mem_univ s)
  have hTri(t:Fin k):dist (x s) (x t)≤D s+D t:=by
    simpa only [D,dist_comm (x s) r] using dist_triangle (x s) r (x t)
  have hsum:(∑t:Fin k,dist (x s) (x t))≤((k:ℝ)+1)*(∑t:Fin k,D t):=by
    calc
      _≤∑t:Fin k,(D s+D t):=Finset.sum_le_sum fun t _=>hTri t
      _=(k:ℝ)*D s+∑t:Fin k,D t:=by simp [Finset.sum_add_distrib,nsmul_eq_mul]
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg k)]
  rw [←Real.exp_sum,←Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [←Finset.mul_sum,←Finset.mul_sum]
  change ρ*(∑t:Fin k,dist (x s) (x t))≤((k:ℝ)+1)*ρ*(∑t:Fin k,D t)
  exact (mul_le_mul_of_nonneg_left hsum hρ).trans_eq (by ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePinnedRootWeight432
