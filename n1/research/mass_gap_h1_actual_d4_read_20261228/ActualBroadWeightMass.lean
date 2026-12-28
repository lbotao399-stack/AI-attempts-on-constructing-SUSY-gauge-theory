import XuGap.ActualBroadWeight
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap
theorem actualBroadWeight_mass (h : Momentum → ℝ) (hm : (∫ x,h x)=1) (n : ℕ) :
    (∫ x,actualBroadWeight h n x) = (1+(n:ℝ))^5 := by
  let c : ℝ := 1+(n:ℝ)
  have hc : 0 ≤ c := by positivity
  have hd : Module.finrank ℝ Momentum=4 := by simp [Momentum,finrank_euclideanSpace]
  change (∫ x,c*h (c⁻¹ • x))=c^5
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume h hc,hd,hm,smul_eq_mul,mul_one]
  ring
#print axioms XuGap.actualBroadWeight_mass
end XuGap
