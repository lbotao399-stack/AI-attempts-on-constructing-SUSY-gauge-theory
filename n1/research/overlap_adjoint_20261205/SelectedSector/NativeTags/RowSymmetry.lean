import NativeTags.Join

/-! At a frozen row minimized at the identity the squared chord objective is inversion invariant, including a zero quaternion mean. No division by the mean occurs in the degenerate case. -/
namespace XuGap.NativeTags
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualRepairPathCompatibility851
open scoped Matrix Matrix.Norms.L2Operator

theorem mirror {K : Type} [Fintype K] (A : K → SU2) (w : K → ℝ)
    (t : ∑ i, w i = 1) (h : ∀ q, actualObjective A w 1 ≤ actualObjective A w q)
    (q : SU2) : actualObjective A w q = actualObjective A w q⁻¹ := by
  by_cases e : actualAvg A w = 0
  · rw [actualObjectiveRead A w t,actualObjectiveRead A w t,e,inner_zero_right,inner_zero_right]
  have a := actualUniqueMean A w t e 1
  have b := a.2 (le_antisymm (h _) a.1)
  have c := actualObjectiveGap A w t e q
  have d := actualObjectiveGap A w t e q⁻¹
  rw [← b,inv_one,mul_one] at c d
  rw [chordInv] at d
  exact sub_left_inj.mp (c.trans d.symm)

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.mirror
