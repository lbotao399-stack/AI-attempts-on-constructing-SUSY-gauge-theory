import XuGap.OriginalShortActualCapHistory851
namespace XuGap.NativeSchwartz
open scoped BigOperators
/-- Original Schedule Step(9): telescoping adjacent radii pays the
actual coupled-discrepancy box, no absolute summability of Δ_s. -/
theorem originalShortFitRadiusBudget851 (r d:ℕ→ℝ)
    (h:∀ j,4*d j≤r (j+1)-r j)(n:ℕ):
    ∑ j∈Finset.range n,d j≤(r n-r 0)/4:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ];linarith [h n]
/-- Original Schedule Step(9) third inequality: telescope normalized
discrepancies over the actual shared trial vector. -/
theorem originalShortFitLipschitzBudget851 (r d Z:ℕ→ℝ)
    (hZ:∀ j,0≤(Z j)⁻¹)
    (h:∀ j,400*d j/r (j+1)≤(Z j)⁻¹-(Z (j+1))⁻¹)(n:ℕ):
    ∑ j∈Finset.range n,d j/r (j+1)≤(Z 0)⁻¹/400:=by
  have h' : ∑ j∈Finset.range n,d j/r (j+1)≤((Z 0)⁻¹-(Z n)⁻¹)/400:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Finset.sum_range_succ]
      have hh:=h n
      rw [show 400*d n/r (n+1)=400*(d n/r (n+1)) by ring] at hh
      linarith
  exact h'.trans (by linarith [hZ n])
#print axioms originalShortFitRadiusBudget851
#print axioms originalShortFitLipschitzBudget851
end XuGap.NativeSchwartz
