import XuGap.ActualFarGridSymbol
noncomputable section
open MeasureTheory Filter Topology Finset
namespace XuGap
theorem actualFarMean_finite (n:ℕ) (k:ℝ):
    actualFarMean n k=(actualFarN n:ℂ)⁻¹*
      ∑ j:Fin (actualFarN n),timePhase k (((j:ℕ):ℝ)/((n:ℝ)+1)):=by
  rw [actualFarMean,←Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  unfold actualFarStep timePhase
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

#print axioms XuGap.actualFarMean_finite
end XuGap
