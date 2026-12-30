import SeaFilter.Multiplicity

/-! Extend the double-resolution argument from gauge frames to the full group of lattice basis changes used above. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {n : ℕ} [NeZero n]

variable (g : Symmetry n) (U : Config n)

theorem move_energy :
    g.basis.actOp (inverseEnergy U) = inverseEnergy (g.move U) := by
  rw [inverseEnergy, map_mul, g.basis.act_star, overlap_move _ (g.wilson U)]
  rfl

theorem move_right (c : ℝ) :
    g.basis.actOp (heightProjection U c) * inverseEnergy (g.move U) =
      ((c^2 : ℝ) : ℂ) • g.basis.actOp (heightProjection U c) := by
  have comm := height_commutes (U := U) (Commute.refl (inverseEnergy U)) c
  rw [← move_energy, ← map_mul, comm.eq, height_energy, map_smul]

theorem distinct_blocks {c d : ℝ} (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows (g.move U))
    (hne : c ≠ d) :
    g.basis.actOp (heightProjection U c) * heightProjection (g.move U) d = 0 := by
  have he : ((c^2 : ℝ) : ℂ) ≠ ((d^2 : ℝ) : ℂ) := by
    intro e
    exact hne (by simpa only [Real.sqrt_sq (height_nonneg hc), Real.sqrt_sq (height_nonneg hd)]
      using congrArg Real.sqrt (Complex.ofReal_injective e))
  have e := mul_assoc (g.basis.actOp (heightProjection U c)) (inverseEnergy (g.move U))
    (heightProjection (g.move U) d)
  rw [move_right, height_energy, smul_mul_assoc, mul_smul_comm] at e
  exact (smul_eq_zero.mp (by rw [sub_smul]; exact sub_eq_zero.mpr e :
    (((c^2 : ℝ) : ℂ) - ((d^2 : ℝ) : ℂ)) •
      (g.basis.actOp (heightProjection U c) * heightProjection (g.move U) d) = 0)).resolve_left
      (sub_ne_zero.mpr he)

theorem move_filter (q : ℝ → ℂ) :
    g.basis.actOp (filterOp U q) = filterOp (g.move U) q := by
  have hu : ∑ c ∈ spectrumRows U, g.basis.actOp (heightProjection U c) = 1 := by
    rw [← map_sum, spectral_partition, g.basis.act_one]
  conv_lhs =>
    rw [← mul_one (g.basis.actOp (filterOp U q)), ← spectral_partition (g.move U)]
  conv_rhs =>
    rw [← one_mul (filterOp (g.move U) q), ← hu]
  unfold filterOp
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_smul, smul_mul_assoc, mul_smul_comm]
  by_cases e : c = d
  · rw [e]
  · rw [distinct_blocks g U hc hd e, smul_zero, smul_zero]

#print axioms XuGap.SeaFilter.move_energy
#print axioms XuGap.SeaFilter.move_right
#print axioms XuGap.SeaFilter.distinct_blocks
#print axioms XuGap.SeaFilter.move_filter

end XuGap.SeaFilter
