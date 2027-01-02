import NativeTags.Pivot

/-! A second difference of the two objectives is one product of the relative rotation and the change in the pair word. Keep the sign from the trace identity. -/
namespace XuGap.NativeTags
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
open ActualFrameRowMinimizer851 ActualPredictorTrueMean851 ActualNativeQuaternionChord851
open ActualRepairPathCompatibility851
open scoped Matrix Matrix.Norms.L2Operator

open AxialCopies (distance relative cyclic)
open PatchGap (scalar)

theorem four (p q u v : SU2) :
    (chord (p*u*q⁻¹)^2-chord u^2) - (chord (p*v*q⁻¹)^2-chord v^2) =
      2*scalar ((1-fundamental (q⁻¹*p))*(fundamental u-fundamental v)) := by
  rw [cyclic (p*u),cyclic (p*v),← mul_assoc,← mul_assoc q⁻¹ p v]
  simp only [value,fund_mul,sub_mul,mul_sub,one_mul,map_sub]
  ring

theorem product_bound (p q u v : SU2) :
    (chord (p*u*q⁻¹)^2-chord u^2) - (chord (p*v*q⁻¹)^2-chord v^2) ≤
      2*chord (p*q⁻¹)*distance u v := by
  rw [four,mul_assoc,cyclic p]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (le_abs_self _).trans ((scalar_norm _).trans ((norm_mul_le _ _).trans_eq (by
    rw [ActualNativeAdjointPathLipschitz851.fundamentalChordNorm,distance])))

theorem young (p q u v : SU2) (c : ℝ) (hc : 0 ≤ c) :
    c*((chord (p*u*q⁻¹)^2-chord u^2) - (chord (p*v*q⁻¹)^2-chord v^2)) ≤
      c^2/2*chord (p*q⁻¹)^2 + 2*distance u v^2 := by
  refine (mul_le_mul_of_nonneg_left (product_bound p q u v) hc).trans ?_
  nlinarith only [sq_nonneg (c*chord (p*q⁻¹) - 2*distance u v)]

end
end XuGap.NativeTags
#print axioms XuGap.NativeTags.four
#print axioms XuGap.NativeTags.product_bound
#print axioms XuGap.NativeTags.young
