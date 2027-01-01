import Su2Mass.VacuumProduct

/-! The full sea weight is increasing on the positive mass axis and right-continuous at the massless endpoint. It may vanish there on an individual field. -/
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

open ActualD01SpectralProjection

theorem vacuum_increasing (r : FixedRegulator) (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0)
    (hm : 0 ≤ m) (hmt : m ≤ t) : (vacuum U m).re ≤ (vacuum U t).re := by
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide)
    (vacuum_nonnegative r.beta U r.geometry.even ha t (hm.trans hmt))
  rw [vacuum_product r.geometry.even ha,vacuum_product r.geometry.even ha]
  apply Finset.prod_le_prod
  · intro i _
    exact add_nonneg (energy_interval ha i).1
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (energy_interval ha i).2))
  intro i _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hmt 2)
    (sub_nonneg.mpr (energy_interval ha i).2))

theorem weight_increasing (r : FixedRegulator) (hm : 0 ≤ m) (hmt : m ≤ t) :
    massWeight r m ≤ massWeight r t := by
  intro U
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [massWeight,ha]
  exact mul_le_mul_of_nonneg_left (vacuum_increasing r U ha hm hmt) (density_nonneg _ _)

theorem sea_integral (r : FixedRegulator) (m : ℝ) :
    massZ r m = ∫ U, massWeight r m U ∂linkMeasure r.geometry.n := by
  rw [massZ,mass_denominator r m,Complex.ofReal_re]

theorem partition_increasing (r : FixedRegulator) (hm : 0 ≤ m) (hmt : m ≤ t) :
    massZ r m ≤ massZ r t := by
  rw [sea_integral,sea_integral]
  exact integral_mono (mass_integrable _ _) (mass_integrable _ _) (weight_increasing r hm hmt)

theorem weight_difference (r : FixedRegulator) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (U : r.gaugeConfig) :
    ‖massWeight r m U - massWeight r t U‖ ≤ massWeight r 1 U *
      (((slotCount r.geometry.n).factorial:ℝ) * ((slotCount r.geometry.n:ℝ) * |m-t|)) := by
  have h1 := (test_mass hm ht U (P:=1) ⟨_,Presentation.unit _ _⟩).2
  rw [test_unit_norm r one_pos le_rfl,mul_one] at h1
  rw [← Complex.norm_real,Complex.ofReal_sub,mass_cast,mass_cast]
  simp only [testDensity,Pi.one_apply,field_empty] at h1
  exact h1.trans_eq (by ring)

theorem partition_difference (r : FixedRegulator) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |massZ r m - massZ r t| ≤ massZ r 1 *
      (((slotCount r.geometry.n).factorial:ℝ) * ((slotCount r.geometry.n:ℝ) * |m-t|)) := by
  let a := ((slotCount r.geometry.n).factorial:ℝ) * ((slotCount r.geometry.n:ℝ) * |m-t|)
  have hi := integral_mono ((mass_integrable r m).sub (mass_integrable r t)).norm
    ((mass_integrable r 1).mul_const a) (fun U => weight_difference r hm ht U)
  simp only [Pi.sub_apply,MeasureTheory.integral_mul_const] at hi
  rw [sea_integral,sea_integral,sea_integral,← MeasureTheory.integral_sub (mass_integrable r m) (mass_integrable r t),
    ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans hi

end XuGap.Su2Construction
end
