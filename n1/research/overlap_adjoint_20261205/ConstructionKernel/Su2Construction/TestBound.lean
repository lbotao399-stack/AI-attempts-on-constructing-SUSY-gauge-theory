import Su2Construction.TestIntegrable
import Su2Construction.GramIntegral

/-! Total variation control for every gauge event on the original
partition. Includes mixed-degree and both odd and even words. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

variable {m : ℝ}

theorem presentation_dominate (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (U : r.gaugeConfig) (h : Presentation r μ P s) :
    ‖testDensity r m P U‖ ≤ massWeight r m U * s := by
  induction h with
  | zero => simp [testDensity]
  | agree he _ ih => rw [← density_agree m he]; exact ih
  | add _ _ a b =>
    rw [density_add,Pi.add_apply,mul_add]
    exact (norm_add_le _ _).trans (add_le_add a b)
  | word c f C L _ _ hC _ bc bf =>
    rw [density_word]
    refine gram_dominate r m μ hp ht hm U (f U) (c U) fun ha => ?_
    have hn : ∀ j, 0 ≤ Real.sqrt μ⁻¹ * len (f U j) :=
      fun j => mul_nonneg (Real.sqrt_nonneg _) (len_nonneg _)
    exact mul_le_mul (bc U ha) (Finset.prod_le_prod (fun j _ => hn j)
      fun j _ => mul_le_mul_of_nonneg_left (bf U ha j) (Real.sqrt_nonneg _))
        (Finset.prod_nonneg fun j _ => hn j) hC

theorem test_dominate (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (U : r.gaugeConfig) (h : finiteTest r μ P) :
    ‖testDensity r m P U‖ ≤ massWeight r m U * testNorm r μ P :=
  le_test_mul h (nonnegative_mass_weight r m (hp.trans_le hm) U)
    fun _ hs => presentation_dominate hp ht hm U hs

theorem test_total (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) (h : finiteTest r μ P) :
    IntegrableOn (fun U => testDensity r m P U /
      denominator (n := r.geometry.n) r.beta m) S (linkMeasure r.geometry.n) ∧
    (∫ U in S, ‖testDensity r m P U / denominator (n := r.geometry.n) r.beta m‖
      ∂linkMeasure r.geometry.n) ≤ testNorm r μ P ∧
    ‖testIntegral r m P S‖ ≤ testNorm r μ P :=
  ⟨((test_integrable m h).div_const _).restrict,integrate_mass r m (hp.trans_le hm)
    (test_nonneg _ _ _) S _ (fun U => test_dominate hp ht hm U h)⟩

theorem test_event (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) (h : finiteTest r μ P) :
    (∫ U in S, ‖testDensity r m P U / denominator (n := r.geometry.n) r.beta m‖
      ∂linkMeasure r.geometry.n) ≤
      (∫ U in S, massWeight r m U ∂linkMeasure r.geometry.n) / massZ r m * testNorm r μ P := by
  have hz := massZ_pos r m (hp.trans_le hm)
  have hi := ((mass_integrable r m).div_const (massZ r m)).mul_const (testNorm r μ P)
  rw [← integral_div,← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    hi.restrict (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [norm_div,← massZ_cast,Complex.norm_of_nonneg hz.le,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (test_dominate hp ht hm U h) hz.le

theorem test_odd (r : FixedRegulator) (m : ℝ) (S : Set r.gaugeConfig)
    {k : ℕ} (hk : Odd k) (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    testIntegral r m (insertion r c f) S = 0 := by
  simp only [testIntegral,density_word,field_odd hk,mul_zero,zero_div,integral_zero]

theorem test_empty (r : FixedRegulator) (hm : 0 ≤ m) :
    testIntegral r m 1 Set.univ = 1 := by
  simp only [testIntegral,Measure.restrict_univ,testDensity,
    Pi.one_apply,field_empty,integral_div,← mass_cast,integral_complex_ofReal,
    ← massZ_eq, massZ_cast]
  exact div_self (denominator_ne r m hm)

theorem test_unit_norm (r : FixedRegulator) (hp : 0 < μ) (ht : μ ≤ 1) :
    testNorm r μ 1 = 1 := by
  have h := Presentation.unit r μ
  have hl := (test_total hp ht ht Set.univ ⟨_,h⟩).2.2
  rw [test_empty _ zero_le_one,norm_one] at hl
  exact le_antisymm (presentation_bounds h) hl

theorem test_product_bound (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    ‖testIntegral r m (P * Q) S‖ ≤ testNorm r μ P * testNorm r μ Q :=
  (test_total hp ht hm S (h.mul g)).2.2.trans (test_mul h g)

end XuGap.Su2Construction
end
