import ChargeLimit.ContactPositive
import ChargeLimit.ContactPath

/-! A strict finite observable obtained from the all-contact identity.
No large-volume lower bound is used. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator

variable {c : SU2 → ℝ}

theorem coincident_integral (hc : IsCutoff c) (hw : IndexWindow N c) (β : ℝ)
    (x : Lattice N) (i k : Fin 4) :
    latticeIntegral β c (localPair x i k) =
      (↑(∫ U, curvature x i k U * density β c U ∂gaugeMeasure (N*2)) : ℂ) *
        massIntegral N := by
  rw [← integral_complex_ofReal,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change (wilsonWeight β c U : ℂ) *
    reading (opposite N) (fermionLinks U) (localPair x i k U) = _
  dsimp only
  by_cases he : wilsonWeight β c U = 0
  · simp [density,he]
  obtain ⟨hr,j,hj⟩ := hw β U he
  rw [local_energy hr hj,Complex.ofReal_mul,mul_assoc,← weighted_one _ hc]
  change (wilsonWeight β c U : ℂ) * (_ * _) = _ *
    ((wilsonWeight β c U : ℂ) * reading (opposite N) (fermionLinks U) 1)
  rw [mul_left_comm]

def measured (β : ℝ) (c : SU2 → ℝ) (x : Lattice N) (i k : Fin 4) : ℝ :=
  (∫ U, curvature x i k U * density β c U ∂gaugeMeasure (N*2)) /
    (∫ U, density β c U ∂gaugeMeasure (N*2))

theorem coincident_eq (hc : IsCutoff c) (hw : IndexWindow N c) (β : ℝ)
    (x : Lattice N) (i k : Fin 4) :
    expectation β c (localPair x i k) = (measured β c x i k : ℂ) := by
  rw [expectation,coincident_integral hc hw,vacuum_eq _ _ hc,measured,
    mul_div_mul_right _ _ mass_ne,Complex.ofReal_div]

theorem measured_pos (hc : IsCutoff c) (β : ℝ) (x : Lattice N) {i k : Fin 4}
    (hne : i ≠ k) : 0 < measured β c x i k :=
  div_pos (weighted_positive β hc (curvature_continuous x i k)
    (fun _ => energy_nonneg _) (positive_near x hne)) (vacuum_pos N β hc)

theorem measured_le (hc : IsCutoff c) (β : ℝ) (x : Lattice N) {i k : Fin 4}
    (hne : i ≠ k) : measured β c x i k ≤ (1/1000:ℝ)^2 := by
  rw [measured,div_le_iff₀ (vacuum_pos N β hc),← integral_const_mul]
  refine integral_mono (((curvature_continuous x i k).mul
    (density_continuous N β hc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((density_integrable N β hc).const_mul _) fun U => ?_
  by_cases he : wilsonWeight β c U = 0
  · simp [density,he]
  exact mul_le_mul_of_nonneg_right
    ((energy_upper _).trans (pow_le_pow_left₀ (norm_nonneg _) (wilson_small hc he _ _ _ hne) 2))
    (density_nonneg hc _)

end ChargeLimit.Contact
