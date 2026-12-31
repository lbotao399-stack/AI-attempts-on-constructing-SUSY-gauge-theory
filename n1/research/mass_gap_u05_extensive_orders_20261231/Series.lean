import LinkVolume.PowerDiff

/-! The binomial sign series and its Lipschitz constant on a fixed closed norm ball. -/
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

theorem binom_size (h : ‖A‖ ≤ r) (a : r < 1) :
    ‖binMatrix A‖ ≤ (1-r)⁻¹ := by
  have w := (norm_nonneg _).trans h
  have t := binMatrix_abs_summable A (h.trans_lt a)
  rw [← tsum_geometric_of_lt_one w a]
  apply (norm_tsum_le_tsum_norm t).trans
  refine t.tsum_le_tsum ?_ (summable_geometric_of_lt_one w a)
  intro k
  dsimp only
  rw [norm_smul,Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (c_norm k)).trans (pow_cost h k)

theorem binom_dist (h : ‖A‖ ≤ r) (e : ‖B‖ ≤ r) (p : 0 < r) (a : r < 1) :
    ‖binMatrix A-binMatrix B‖ ≤ ‖A-B‖/(1-r)^2 := by
  have u := (binMatrix_abs_summable A (h.trans_lt a)).of_norm
  have v := (binMatrix_abs_summable B (e.trans_lt a)).of_norm
  have w := cost_sum p a ‖A-B‖
  rw [binMatrix,binMatrix,← u.tsum_sub v,← w.tsum_eq]
  have t := (u.sub v).norm
  refine (norm_tsum_le_tsum_norm t).trans (t.tsum_le_tsum ?_ w.summable)
  intro k
  dsimp only [Pi.sub_apply]
  rw [← smul_sub,norm_smul,Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (c_norm k)).trans (diff_cost h e p k)

#print axioms LinkVolume.binom_size
#print axioms LinkVolume.binom_dist

end LinkVolume
end
