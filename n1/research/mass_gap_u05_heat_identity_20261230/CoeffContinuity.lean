import ThermalWords.FiniteSupport

/-! No measurable choice of words is needed. The finite sum of coefficient norms is continuous, including when individual coefficients vanish. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2VacuumSign XuGap.ActualU2SpinReality XuGap.ActualU2GWAlgebra
open XuGap.OriginalMeasure
variable {S T : Op n} {k : ℕ}

theorem cost_continuous (h : P ∈ Good n) (f : FreeMonoid (Slot n) → ℝ) :
    Continuous fun U => ∑ l ∈ (coeffs (P U)).support, ‖coeffs (P U) l‖ * f l := by
  obtain ⟨s,hs⟩ := common_support h
  have e (U : Config n) : (∑ l ∈ (coeffs (P U)).support, ‖coeffs (P U) l‖ * f l) =
      ∑ l ∈ s, ‖coeffs (P U) l‖ * f l :=
    Finsupp.sum_of_support_subset _ (hs U) (fun l z => ‖z‖ * f l) (by simp)
  simp_rw [e]
  exact continuous_finset_sum s fun l _ => (coeffs_cont h l).norm.mul continuous_const

theorem pairCost_continuous (h : P ∈ Good n) :
    Continuous fun U => pairCost (P U) := cost_continuous h _

theorem totalCoeffs_continuous (h : P ∈ Good n) :
    Continuous fun U => totalCoeffs (P U) := by
  simpa only [mul_one,totalCoeffs] using cost_continuous h (fun _ => 1)

omit [NeZero n] in
theorem cost_nonneg (w : Obs n) : 0 ≤ pairCost w := by
  unfold pairCost
  exact Finset.sum_nonneg fun _ _ => by positivity

omit [NeZero n] in
theorem cost_le (w : Obs n) : pairCost w ≤ totalCoeffs w * (pairCount n:ℝ) := by
  rw [pairCost,totalCoeffs,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l _
  have e := double_count n
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact_mod_cast (by omega : (slotCount n - l.toList.length)/2 ≤ pairCount n)

#print axioms ThermalWords.cost_continuous
#print axioms ThermalWords.pairCost_continuous
#print axioms ThermalWords.totalCoeffs_continuous
#print axioms ThermalWords.cost_nonneg
#print axioms ThermalWords.cost_le

end ThermalWords
end
