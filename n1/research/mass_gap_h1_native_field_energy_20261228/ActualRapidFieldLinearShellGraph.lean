import XuGap.ActualRapidFieldGraphEnergy
import XuGap.ActualDifferenceKernel
noncomputable section
open scoped BigOperators InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualRapidBandMap_linear_shell_graph (A : ActualRapidBandMap T.resolution)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ j k v, ‖T.resolution.band j (A.column k v)‖ ≤
      C*(1+(j:ℝ)+k)/(1+|(j:ℝ)-k|)^3*‖v‖)
    (x : T.resolution.smooth) :
    ‖A.value T.resolution x‖^2 ≤ (8*C)^2*‖((x+actualEnergyGenerator T x:T.resolution.smooth):H)‖^2 := by
  let b (j k : ℕ) := 2*C*(1/(1+|(j:ℝ)-k|)^2)
  have hrow (j n : ℕ) : ∑ k ∈ Finset.range n,b j k ≤ 8*C := by
    unfold b
    rw [← Finset.mul_sum]
    have hr := mul_le_mul_of_nonneg_left (actualDifferenceKernel_row j n) (by positivity : 0 ≤ 2*C)
    convert hr using 1; ring
  have hcol (k n : ℕ) : ∑ j ∈ Finset.range n,b j k ≤ 8*C := by
    unfold b
    rw [← Finset.mul_sum]
    have hr := mul_le_mul_of_nonneg_left (actualDifferenceKernel_col k n) (by positivity : 0 ≤ 2*C)
    convert hr using 1; ring
  have hcost (j k : ℕ) (v : H) : ‖T.resolution.band j (A.column k v)‖ ≤ b j k*(1+(k:ℝ))*‖v‖ :=
    (h j k v).trans (mul_le_mul_of_nonneg_right (actualLinearBlock_normalize j k C hC) (norm_nonneg v))
  simpa only [pow_two] using actualRapidBandMap_graph_energy T A b (8*C) (8*C)
    (by positivity) (by positivity) (fun _ _ => by unfold b; positivity) hrow hcol hcost x

#print axioms XuGap.actualRapidBandMap_linear_shell_graph
end XuGap
