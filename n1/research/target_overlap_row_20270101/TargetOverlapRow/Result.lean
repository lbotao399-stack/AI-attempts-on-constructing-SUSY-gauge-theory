import TargetOverlapRow.Integrate

/-! The absolute integral of the two same-link terms, with one fixed first component. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
variable (e : Paper.Lattice N × Fin 4) (a : Fin 3) (i : Component N)
variable (y : Paper.Lattice N) (ρ σ t : Fin 4)

theorem pair_bound (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (m : ℕ) (d : far m y e) :
    Integrable (signedValue e a i y ρ σ t β c) (gaugeMeasure (N*2)) ∧
    (∫ U, ‖signedValue e a i y ρ σ t β c U‖ ∂gaugeMeasure (N*2)) ≤
      amplitude * rate^m * √3 * √(1 + 2 * ‖actualCenterSecond N β c‖) ∧
    ‖expectation β c (signedPair e a i y ρ σ t)‖ ≤
      amplitude * rate^m * √3 * √(1 + 2 * ‖actualCenterSecond N β c‖) := by
  let B := amplitude * rate^m * √3
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg amp_pos.le (pow_nonneg rate_pos.le _))
    (Real.sqrt_nonneg _)
  have g := cost N β hc
  have f := g.1.const_mul B
  have u := ae_of_all (gaugeMeasure (N*2)) (signed_major e a i y ρ σ t β hc s m d)
  have v := f.mono' (signed_measured e a i y ρ σ t β hc) u
  have k := integral_mono_ae v.norm f u
  rw [integral_const_mul] at k
  have z := k.trans (mul_le_mul_of_nonneg_left g.2 hB)
  rw [← signed_reading]
  exact ⟨v, z, (norm_integral_le_integral_norm _).trans z⟩

theorem one_mass (β : ℝ) (hc : IsCutoff c) (s : OnSupport N c)
    (m : ℕ) (d : far m y e) {u : ℝ} (hu : 0 < u) :
    ‖expectation β c (signedPair e a i y ρ σ t)‖ ≤
      amplitude * rate^m * √3 *
        √(1 + 2 * ((‖actualCenterPartition N β c u‖ - 1) / u^2)) := by
  refine (pair_bound e a i y ρ σ t β hc s m d).2.2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg amp_pos.le
    (pow_nonneg rate_pos.le _)) (Real.sqrt_nonneg _))
  exact Real.sqrt_le_sqrt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (susceptibility N β hc hu).2 (by norm_num)))

end
end TargetOverlapRow

#print axioms TargetOverlapRow.pair_bound
#print axioms TargetOverlapRow.one_mass
