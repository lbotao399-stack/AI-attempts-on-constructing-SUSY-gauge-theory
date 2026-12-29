import XuGap.ActualStationaryRecursiveQueries948
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At fixed original plateau, if each true complete local branch query
at level j lies within C a_j in one common physical cover metric,
with a_j=a L^j, all recursively required held leaves stay inside one
uniform multiple of the terminal physical scale. This does not bound
the number of occurrences or whole signed weighted source mass. -/
noncomputable section
namespace XuGap.ActualStationaryRecursivePlateauRadius948
open scoped BigOperators
open XuGap.ActualStationaryRecursiveQueries948

theorem geometric_query_radius (a C L:ℝ) (ha:0≤a) (hC:0≤C) (hL:1<L) (N:ℕ):
    (∑ j∈Finset.range N,C*a*L^j)≤C*a*L^N/(L-1):=by
  rw [←Finset.mul_sum,geom_sum_eq hL.ne']
  have h:=div_le_div_of_nonneg_right (show L^N-1≤L^N by linarith) (show 0≤L-1 by linarith)
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hC ha)).trans_eq (by rw [mul_div_assoc])

variable {K:Type*} [DecidableEq K]
theorem complete_plateau_radius (R:QueryStages (K:=K))
    (dist:K→K→ℝ) (a C L:ℝ) (ha:0≤a) (hC:0≤C) (hL:1<L)
    (hzero:∀ k,dist k k=0) (htri:∀ k q r,dist k r≤dist k q+dist q r)
    (hR:∀ j k q,q∈R j k→dist k q≤C*a*L^j) (j:ℕ) (k q:K)
    (hq:q∈completeQueries R j k):
    dist k q≤C*a*L^j/(L-1):=
  (completeQueries_radius R dist (fun j=>C*a*L^j) hzero htri hR j k q hq).trans
    (geometric_query_radius a C L ha hC hL j)

end XuGap.ActualStationaryRecursivePlateauRadius948
end
#print axioms XuGap.ActualStationaryRecursivePlateauRadius948.geometric_query_radius
#print axioms XuGap.ActualStationaryRecursivePlateauRadius948.complete_plateau_radius

