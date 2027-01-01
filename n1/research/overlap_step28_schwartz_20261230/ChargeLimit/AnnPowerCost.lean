import ChargeLimit.AnnPower

/-! A linear and a bounded error integral. Neither introduces a logarithm. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}

lemma third_power (hr : 1 ≤ R) :
    ∫ x in closedBall (0:Space) R, power 3 x ≤ 2 * Real.pi^2 * R := by
  have hh : (∫ r in Icc (1:ℝ) R, r^3 * (1/r^3)) = ∫ _ in Icc (1:ℝ) R, (1:ℝ) := by
    refine setIntegral_congr_fun measurableSet_Icc fun r h => ?_
    have hp := zero_lt_one.trans_le h.1
    field_simp
  rw [power_split hr,hh,setIntegral_const,Real.volume_real_Icc_of_le hr,smul_eq_mul]
  nlinarith [sq_nonneg Real.pi]

lemma fifth_power (hr : 1 ≤ R) :
    ∫ x in closedBall (0:Space) R, power 5 x ≤ 3 * Real.pi^2 := by
  have hh : (∫ r in Icc (1:ℝ) R, r^3 * (1/r^5)) = 1 - R⁻¹ := by
    calc
      _ = ∫ r in Icc (1:ℝ) R, r^(-2:ℤ) := by
        refine setIntegral_congr_fun measurableSet_Icc fun r h => ?_
        have hp := zero_lt_one.trans_le h.1
        rw [zpow_neg]
        norm_num
        field_simp
      _ = _ := by
        have hn : (0:ℝ) ∉ Set.uIcc (1:ℝ) R := by simp [Set.uIcc_of_le hr]
        rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr,
          integral_zpow (Or.inr ⟨by norm_num,hn⟩)]
        norm_num
        ring
  have hR := zero_lt_one.trans_le hr
  rw [power_split hr,hh]
  nlinarith [sq_nonneg Real.pi,show 0 ≤ Real.pi^2 * R⁻¹ by positivity]

end ChargeLimit.Annulus
