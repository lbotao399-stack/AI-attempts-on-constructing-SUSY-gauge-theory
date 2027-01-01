import Su2Mass.MassRows

/-! Use the existing projective presentation at mass floor one to price rows. No positive-mass source estimate is being applied at the massless endpoint. -/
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

variable {P Q : SourcePolynomial r}

theorem one_weight (r : FixedRegulator) (U : r.gaugeConfig) :
    massWeight r 1 U = gaugeDensity r.beta U := by
  rw [massWeight,unit_mass_vacuum r.geometry.even,Complex.one_re,mul_one]

theorem presentation_mass (hm : m ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (U : r.gaugeConfig) (h : Presentation r 1 P u) :
    ‖testDensity r m P U‖ ≤ massWeight r 1 U * ((slotCount r.geometry.n).factorial : ℝ) * u ∧
    ‖testDensity r m P U - testDensity r t P U‖ ≤
      massWeight r 1 U * ((slotCount r.geometry.n).factorial : ℝ) *
        ((slotCount r.geometry.n:ℝ) * |m-t|) * u := by
  rw [one_weight]
  have hg := density_nonneg r.beta U
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [testDensity,ha]
  induction h with
  | zero => simp [testDensity]
  | agree he _ ih => rw [← density_agree m he,← density_agree t he]; exact ih
  | add _ _ hx hy =>
    rw [density_add,density_add,Pi.add_apply,Pi.add_apply,add_sub_add_comm,mul_add,mul_add]
    exact ⟨(norm_add_le _ _).trans (add_le_add hx.1 hy.1),
      (norm_add_le _ _).trans (add_le_add hx.2 hy.2)⟩
  | word c f C L _ _ hC _ bc bf =>
    obtain ⟨hx,hy⟩ := field_change ha hm ht (f:=f U) (L:=L) (fun j i =>
      (PiLp.norm_apply_le ((EuclideanSpace.equiv r.slots ℂ).symm (f U j)) i).trans (bf U ha j))
    rw [density_word,density_word,← mul_sub,← mul_sub]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg,
      inv_one,Real.sqrt_one,one_mul]
    constructor
    · exact (mul_le_mul (bc U ha) (mul_le_mul_of_nonneg_left hx hg)
        (mul_nonneg hg (norm_nonneg _)) hC).trans_eq (by ring)
    · exact (mul_le_mul (bc U ha) (mul_le_mul_of_nonneg_left hy hg)
        (mul_nonneg hg (norm_nonneg _)) hC).trans_eq (by ring)

theorem test_mass (hm : m ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (U : r.gaugeConfig) (h : finiteTest r 1 P) :
    ‖testDensity r m P U‖ ≤ massWeight r 1 U * ((slotCount r.geometry.n).factorial : ℝ) * testNorm r 1 P ∧
    ‖testDensity r m P U - testDensity r t P U‖ ≤
      massWeight r 1 U * ((slotCount r.geometry.n).factorial : ℝ) *
        ((slotCount r.geometry.n:ℝ) * |m-t|) * testNorm r 1 P := by
  have hx := nonnegative_mass_weight r 1 one_pos U
  exact ⟨le_test_mul h (by positivity) fun _ hP => (presentation_mass hm ht U hP).1,
    le_test_mul h (by positivity) fun _ hP => (presentation_mass hm ht U hP).2⟩

end XuGap.Su2Construction
end
