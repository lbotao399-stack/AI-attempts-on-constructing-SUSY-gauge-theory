import Su2Mass.Density

/-! The original Ginsparg–Wilson circle identity gives the squared massive singular values in the same frame for all masses. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

open ActualU2GWAlgebra ActualD01NativeInverse ActualD01SpectralProjection
open ActualU1PolaritySpectralU01
variable [NeZero n] {U : Config n} {β : ℝ}

theorem mass_energy (ha : gaugeDensity β U ≠ 0) (m : ℝ) :
    star (massive U m) * massive U m =
      inverseEnergy U + ((m^2:ℝ):ℂ) • (1 - inverseEnergy U) := by
  unfold massive inverseEnergy
  simp only [star_add,star_smul,star_one,Complex.star_def,Complex.conj_ofReal,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_pow,map_sub,map_one]
  rw [actual_overlap_circle β U ha]
  module

theorem squared_spectrum (ha : gaugeDensity β U ≠ 0) (m : ℝ) :
    star (massive U m) * massive U m =
      spec (energyFrame U) (energyEigen U + m^2 • (1 - energyEigen U)) := by
  rw [mass_energy ha,spec_add,spec_smul,spec_sub,spec_one _ (energyFrame_unitary_right U),
    ← energy_spectral]

theorem energy_interval (ha : gaugeDensity β U ≠ 0) (i : Slot n) :
    energyEigen U i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨energy_eigen_nonnegative U i,?_⟩
  have he : star (energyFrame U) * inverseEnergy U * energyFrame U =
      Matrix.diagonal (fun i => (energyEigen U i : ℂ)) := by
    rw [energy_spectral,spec,← mul_assoc,← mul_assoc,energyFrame_unitary_left,one_mul,
      mul_assoc,energyFrame_unitary_left,mul_one]
  have hv := ActualU1MatrixSpectralU01.unitary_norm _ (energyFrame_unitary_left U)
  have hw := (norm_mul_le (star (energyFrame U)) (inverseEnergy U))
  rw [norm_star,hv,one_mul] at hw
  have hb := (norm_mul_le (star (energyFrame U) * inverseEnergy U) (energyFrame U))
  rw [hv,mul_one] at hb
  have hd := (entry_bound _ i i).trans (hb.trans hw)
  rw [he,Matrix.diagonal_apply_eq,Complex.norm_real,Real.norm_eq_abs,inverseEnergy] at hd
  refine (le_abs_self _).trans (hd.trans ((norm_mul_le _ _).trans ?_))
  rw [norm_star]
  exact mul_le_one₀ (overlap_contraction β U ha) (norm_nonneg _) (overlap_contraction β U ha)

end XuGap.Su2Construction
end
