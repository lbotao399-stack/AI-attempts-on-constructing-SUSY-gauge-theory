import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
/-! Generic geometric summability of exact nonnegative half-price
shells. This sums the countable k-graded masses, not the signed
determinant logarithm itself. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Topology
theorem actualOldNativeDetHalfShellSummable432
    (f:ℕ→ℝ)(C q:ℝ)(hC:0≤C)(hq:0≤q)(hqs:q≤1/2)
    (hf:∀k,0≤f k)(hfq:∀k,f k≤C*q^k):
    Summable f ∧ (∑'k:ℕ,f k)≤2*C:=by
  have hlt:q<1:=by linarith
  have hgeom:Summable (fun k:ℕ=>C*q^k):=(summable_geometric_of_lt_one hq hlt).mul_left C
  have hs:Summable f:=Summable.of_nonneg_of_le hf hfq hgeom
  refine ⟨hs,?_⟩
  calc
    _≤∑'k:ℕ,C*q^k:=hs.tsum_le_tsum hfq hgeom
    _=C*(1-q)⁻¹:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hq hlt]
    _≤2*C:=by
      have hp:0<1-q:=by linarith
      have hInv:(1-q)⁻¹≤2:=by
        rw [←one_div]
        exact (div_le_iff₀ hp).2 (by linarith)
      exact (mul_le_mul_of_nonneg_left hInv hC).trans_eq (by ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetHalfShellSummable432
