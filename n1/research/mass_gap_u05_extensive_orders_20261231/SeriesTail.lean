import LinkVolume.Series

/-! A uniform tail estimate for the literal signed Wilson binomial series. The first omitted power is d. -/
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

def cutSeries (A : Op n) (d : ℕ) :=
  ∑ k ∈ Finset.range d, (signCoeff k:ℂ) • A^k

theorem cut_bound (h : ‖A‖ ≤ r) (a : r < 1) (d : ℕ) :
    ‖binMatrix A - cutSeries A d‖ ≤ r^d * (1-r)⁻¹ := by
  let f := fun k : ℕ => (signCoeff k:ℂ) • A^k
  have p := (norm_nonneg _).trans h
  have t := binMatrix_abs_summable A (h.trans_lt a)
  have g := (summable_geometric_of_lt_one p a).mul_right (r^d)
  have u : Summable (fun k => ‖f (k+d)‖) := (summable_nat_add_iff d).mpr t
  have w : binMatrix A - cutSeries A d = ∑' k, f (k+d) := by
    change ∑' k, f k - _ = _
    rw [← t.of_norm.sum_add_tsum_nat_add d]
    exact add_sub_cancel_left _ _
  rw [w]
  apply (norm_tsum_le_tsum_norm u).trans
  have m : (∑' k, r^k * r^d) = r^d * (1-r)⁻¹ := by
    rw [tsum_mul_right,tsum_geometric_of_lt_one p a,mul_comm]
  apply le_trans _ m.le
  refine u.tsum_le_tsum (fun k => ?_) g
  rw [← pow_add]
  dsimp only [f]
  rw [norm_smul,Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (c_norm _)).trans (pow_cost h _)

#print axioms LinkVolume.cutSeries
#print axioms LinkVolume.cut_bound

end LinkVolume
end
