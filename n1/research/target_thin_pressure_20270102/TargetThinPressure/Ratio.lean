import TargetThinPressure.Density

/-! Both vacuum functionals are formed with the same cutoff, coupling, spin structure and link measure. Cancel the orientation only after integrating. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinVolume (vacuum)

def ratio (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (t : ℝ) :=
  partition (wilsonFamily N β hc) (opposite N) t /
    partition (wilsonFamily N β hc) (opposite N) 0

theorem ratio_nonneg (N : ℕ+) (β : ℝ) (hc : IsCutoff c)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ ratio N β hc t :=
  div_nonneg (partition_nonneg _ _ ht hu) (partition_pos _ _).le

theorem vacuum_eq (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    ‖vacuum N β c‖ =
      partition (wilsonFamily N β hc) (opposite N) 0 * ‖massIntegral N‖ := by
  rw [vacuum, partition_function (N := N) β hc, ← partition_cast, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (partition_pos _ _).le]

theorem ratio_vacuum (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (t : ℝ) :
    ratio N β hc t * ‖vacuum N β c‖ =
      partition (wilsonFamily N β hc) (opposite N) t * ‖massIntegral N‖ := by
  rw [vacuum_eq N β hc,ratio,← mul_assoc,div_mul_cancel₀ _ (partition_pos _ _).ne']

theorem raw_variation (β : ℝ) (hc : IsCutoff c)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (P : List (Component N)) :
    variation β c (fun _ => word P) ≤
      (t⁻¹) ^ (P.length / 2) * (ratio N β hc t * ‖vacuum N β c‖) := by
  rw [ratio_vacuum,inv_pow,inv_mul_eq_div,le_div_iff₀ (pow_pos ht _)]
  exact integrated β hc ht hu P

end
end TargetThinPressure

#print axioms TargetThinPressure.ratio
#print axioms TargetThinPressure.ratio_nonneg
#print axioms TargetThinPressure.vacuum_eq
#print axioms TargetThinPressure.ratio_vacuum
#print axioms TargetThinPressure.raw_variation
