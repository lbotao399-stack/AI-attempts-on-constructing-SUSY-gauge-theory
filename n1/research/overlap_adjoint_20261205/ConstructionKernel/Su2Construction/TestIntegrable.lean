import Su2Construction.TestSeparation
import Su2Construction.Normalization

/-! Absolute integrability for arbitrary measurable coefficients bounded
on the active gauge domain. This argument also works at zero mass. -/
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

variable (m : ℝ)

theorem density_agree (h : sameSource r P Q) : testDensity r m P = testDensity r m Q := by
  funext U
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [testDensity,ha]
  rw [testDensity,testDensity,h U ha]

theorem density_add (P Q : SourcePolynomial r) :
    testDensity r m (P + Q) = testDensity r m P + testDensity r m Q := by
  funext U
  simp only [testDensity,Pi.add_apply,map_add,mul_add]

theorem density_word {k : ℕ} (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ)
    (U : r.gaugeConfig) : testDensity r m (insertion r c f) U =
      c U * ((gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U)) := by
  rw [testDensity,insertion,map_smul,field_read,smul_eq_mul,mul_left_comm]

theorem word_integrable {k : ℕ} (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) (C : ℝ) (L : Fin k → ℝ)
    (hc : Measurable c) (hf : Measurable f) (hC : 0 ≤ C)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C)
    (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (f U i) ≤ L i) :
    Integrable (testDensity r m (insertion r c f)) (linkMeasure r.geometry.n) := by
  classical
  let u := fun (v : Fin k → r.slots) j => Pi.basisFun ℂ r.slots (v j)
  let w := fun (v : Fin k → r.slots) (U : r.gaugeConfig) =>
    (gaugeDensity r.beta U : ℂ) * fieldWord U m k (u v)
  let b := fun (v : Fin k → r.slots) (U : r.gaugeConfig) => c U * ∏ j, f U j (v j)
  have he : testDensity r m (insertion r c f) = fun U => ∑ v, b v U * w v U := by
    funext U
    rw [testDensity,insertion,blade_basis,Finset.smul_sum,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [map_smul,field_read,smul_eq_mul,b,w,u]
    ring
  rw [he]
  refine integrable_finset_sum _ fun v _ => ?_
  have hi : Integrable (w v) (linkMeasure r.geometry.n) :=
    coefficient_integrable r m (f := fun _ => u v) ⟨_,continuous_const,fun _ _ => rfl⟩
  have hb : Measurable (b v) :=
    hc.mul (Finset.measurable_prod _ fun j _ => measurable_pi_iff.mp
      (measurable_pi_iff.mp hf j) (v j))
  refine (hi.norm.const_mul (C * ∏ j, L j)).mono'
    (hb.aestronglyMeasurable.mul hi.aestronglyMeasurable) (Eventually.of_forall fun U => ?_)
  dsimp only
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [w,ha]
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  unfold b
  rw [norm_mul,norm_prod]
  refine mul_le_mul (bc U ha) (Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC
  exact fun j _ => (PiLp.norm_apply_le ((EuclideanSpace.equiv r.slots ℂ).symm (f U j))
    (v j)).trans (bf U ha j)

theorem test_integrable (h : finiteTest r μ P) :
    Integrable (testDensity r m P) (linkMeasure r.geometry.n) := by
  obtain ⟨s,hs⟩ := h
  induction hs with
  | zero => rw [show testDensity r m 0 = 0 by funext U; simp [testDensity]]; exact integrable_zero _ _ _
  | add _ _ h g => rw [density_add]; exact h.add g
  | agree h _ g => rw [← density_agree m h]; exact g
  | word c f C L hc hf hC _ bc bf => exact word_integrable m c f C L hc hf hC bc bf

theorem integral_agree (S : Set r.gaugeConfig) (h : sameSource r P Q) :
    testIntegral r m P S = testIntegral r m Q S := by
  rw [testIntegral,testIntegral,density_agree m h]

theorem test_add (S : Set r.gaugeConfig) (hp : finiteTest r μ P) (hq : finiteTest r μ Q) :
    testIntegral r m (P + Q) S = testIntegral r m P S + testIntegral r m Q S := by
  simp only [testIntegral,density_add,Pi.add_apply,add_div]
  exact integral_add ((test_integrable m hp).div_const _).restrict
    ((test_integrable m hq).div_const _).restrict

theorem test_linear (S : Set r.gaugeConfig) (P : SourcePolynomial r) (z : ℂ) :
    testIntegral r m (z • P) S = z * testIntegral r m P S := by
  rw [testIntegral,testIntegral,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun U => by
    simp only [testDensity,Pi.smul_apply,map_smul,smul_eq_mul]
    ring)

theorem test_on_word (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ)
    (S : Set r.gaugeConfig) : testIntegral r m (insertion r c q.rows) S = measured r m q c S := by
  simp only [testIntegral,density_word,measured,coefficient,mul_div_assoc]

end XuGap.Su2Construction
end
