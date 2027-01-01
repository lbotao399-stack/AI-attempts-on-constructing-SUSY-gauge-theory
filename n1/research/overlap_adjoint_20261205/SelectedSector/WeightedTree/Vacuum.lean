import WeightedTree.Borel

/-! The actual U01 vacuum denominator on the retained Haar array. No partition function is divided out or changed. The pushforward works also at mass zero. -/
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

def partition (A : Config n) := (gaugeDensity β A : ℂ)*vacuum A m

theorem partition_measurable : Measurable (partition (n:=n) β m) :=
  (Complex.measurable_ofReal.comp (gaugeDensity_continuous _).measurable).mul (vacuum_measurable m)

theorem partition_fixed : TreePaths.Invariant l p (partition β m) := by
  intro g _ U
  rw [partition,partition,density,pfaffian]

include odd in
theorem vacuum_exact :
    (Integrable (partition β m) (linkMeasure (l*p)) ↔
      Integrable (partition β m ∘ slice (edges σ l)) (haar (retained (edges σ l)))) ∧
    denominator (n:=l*p) β m =
      ∫ v, (gaugeDensity β (slice (edges σ l) v) : ℂ)*vacuum (slice (edges σ l) v) m
        ∂haar (retained (edges σ l)) :=
  TreePaths.integral σ odd (partition_measurable _ _) (partition_fixed _ _)

include odd in
theorem vacuum_nonzero :
    denominator (n:=l*p) β m ≠ 0 ↔
      (∫ v, partition β m (slice (edges σ l) v) ∂haar (retained (edges σ l))) ≠ 0 := by
  rw [(vacuum_exact β m σ odd).2]
  rfl

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.partition
#print axioms XuGap.WeightedTree.partition_measurable
#print axioms XuGap.WeightedTree.partition_fixed
#print axioms XuGap.WeightedTree.vacuum_exact
#print axioms XuGap.WeightedTree.vacuum_nonzero
