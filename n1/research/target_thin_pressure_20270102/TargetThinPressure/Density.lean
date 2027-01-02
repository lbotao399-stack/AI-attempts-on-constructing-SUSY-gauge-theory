import TargetThinPressure.Weight

/-! The orientation factor is retained on each original gauge field. A zero of the Wilson density contributes zero before regularity is used. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

theorem density_price (β : ℝ) (hc : IsCutoff c)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (P : List (Component N)) (U : Links N) :
    ‖density β c (fun _ => word P) U‖ * t ^ (P.length/2) ≤
      sea (wilsonFamily N β hc) (opposite N) t U * ‖massIntegral N‖ := by
  let w := wilsonFamily N β hc
  let cut := opposite N
  let V := fermionLinks U
  change ‖(w.density U : ℂ) * probe (charge N * overlap cut V) P‖ * _ ≤
    sea w cut t U * _
  by_cases hw : w.density U = 0
  · simp [sea,hw]
  have r := w.regular U hw
  have e : probe (charge N * massive cut V t) [] =
      gluinoIntegral cut V t 0 * massIntegral N := by
    rw [probe,word,List.map_nil,List.prod_nil,mul_one]
    exact gluino_berezin cut V r t
  rw [norm_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (native_word cut V r ht hu P) (norm_nonneg _)).trans ?_
  rw [e,norm_mul,← mul_assoc,← norm_mul,← sea_cast, Complex.norm_real,
    Real.norm_of_nonneg (sea_nonneg w cut ht.le hu U)]

theorem integrated (β : ℝ) (hc : IsCutoff c)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (P : List (Component N)) :
    variation β c (fun _ => word P) * t ^ (P.length/2) ≤
      partition (wilsonFamily N β hc) (opposite N) t * ‖massIntegral N‖ := by
  unfold variation partition
  rw [← integral_mul_const, ← integral_mul_const]
  exact integral_mono ((density_integrable hc β (tame_const (word P))).norm.mul_const _)
    ((sea_integrable _ _ _).mul_const _) (density_price β hc ht hu P)

end
end TargetThinPressure

#print axioms TargetThinPressure.density_price
#print axioms TargetThinPressure.integrated
