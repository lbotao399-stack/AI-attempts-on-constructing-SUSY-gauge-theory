import LinkVolume.FlatLower
import LinkVolume.SeaDist

/-! Preserving a lower singular-value bound with a factor of two in the radius and in the lower estimate. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical

omit [NeZero n] in
theorem squareSum_sub_bound (A B : Op n) :
    squareSum (A-B) ≤ 2*(squareSum A+squareSum B) := by
  rw [← squareSum_parallelogram]
  exact le_add_of_nonneg_left (squareSum_nn _)

omit [NeZero n] in
theorem gram_stability (p : 0 ≤ r) (h : squareSum T ≤ r^2 * squareSum (A*T))
    (e : 2*r * ‖B-A‖ ≤ 1) :
    squareSum T ≤ (2*r)^2 * squareSum (B*T) := by
  have l := squareSum_sub_bound (B*T) ((B-A)*T)
  rw [sub_mul,sub_sub_cancel] at l
  have d := squareSum_product (B-A) T
  rw [sub_mul] at d
  have v := mul_le_mul_of_nonneg_left (l.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl d) (by norm_num))) (sq_nonneg r)
  have w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 2)
    (squareSum_nn T)
  linarith

theorem sea_lower (g : Geometry) {U : Config g.n} (h : gaugeDensity β U ≠ 0)
    (d : 0 ≤ δ) (r : 25214976*(g.n:ℝ)*δ ≤ 1) (e : near U δ) (T : Op g.n) :
    squareSum T ≤ (64*(g.n:ℝ))^2 * squareSum (overlap U*T) := by
  rw [show 64*(g.n:ℝ) = 2*(32*g.n) by ring]
  apply gram_stability (by positivity) (flat_lower g T)
  apply (mul_le_mul_of_nonneg_left (sea_dist h d e) (by positivity)).trans
  linarith

#print axioms LinkVolume.squareSum_sub_bound
#print axioms LinkVolume.gram_stability
#print axioms LinkVolume.sea_lower

end LinkVolume
end
