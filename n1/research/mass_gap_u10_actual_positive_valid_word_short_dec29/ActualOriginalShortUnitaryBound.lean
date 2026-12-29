import Mathlib.Analysis.InnerProductSpace.Adjoint
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Actual matrix link represented on its finite color Hilbert space,
with operator norm. Unitary property supplies contraction used in
the literal ordered holonomy one-hit estimate. -/
theorem actualShortUnitaryBound (U:H→L[ℂ]H) (hU:U∈unitary (H→L[ℂ]H)):‖U‖≤1:=by
  apply U.opNorm_le_bound zero_le_one
  intro x
  rw [ContinuousLinearMap.norm_map_of_mem_unitary hU,one_mul]
#print axioms actualShortUnitaryBound
end XuGap
