import WeightedTree.Invariant

/-! The original U01 expectation on any centered tree. Arbitrary rows retain the full joint Haar pair, covariant ones need only the reduced array. The normalization is the same vacuum in both formulas. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)
open TreePaths (edges retained haar slice frame readback depend separate)
open ActualU1GaugeContinuityU01 (gaugeDensity_continuous)
variable {l p k : ℕ} [NeZero l] [NeZero p]
    (σ : Site p → Equiv.Perm (Fin 4)) (odd : l = 2*(l/2)+1)
    (F : Config (l*p) → Fin k → Slot (l*p) → ℂ)
    (b : ∀ j i, Measurable (fun A => F A j i))
variable (A : Config (l*p)) (t : edges σ l → SU2) (v : retained (edges σ l) → SU2)
open TreePaths (fill reduced)

include odd in
theorem actual :
    expectation β m k F =
      (∫ w, reading β m σ F w ∂law σ l) /
        (∫ v, partition β m (slice (edges σ l) v) ∂haar (retained (edges σ l))) ∧
    (denominator (n:=l*p) β m ≠ 0 ↔
      (∫ v, partition β m (slice (edges σ l) v) ∂haar (retained (edges σ l))) ≠ 0) := by
  refine ⟨?_,vacuum_nonzero β m σ odd⟩
  rw [expectation,(numerator_exact β m σ odd F).2,(vacuum_exact β m σ odd).2]
  rfl

include odd b in
theorem actual_fixed (h : Covariant F) :
    expectation β m k F =
      (∫ v, signed β m F (slice (edges σ l) v) ∂haar (retained (edges σ l))) /
        (∫ v, partition β m (slice (edges σ l) v) ∂haar (retained (edges σ l))) := by
  rw [expectation,(covariant β m σ odd F b h).2,(vacuum_exact β m σ odd).2]
  rfl

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.actual
#print axioms XuGap.WeightedTree.actual_fixed
