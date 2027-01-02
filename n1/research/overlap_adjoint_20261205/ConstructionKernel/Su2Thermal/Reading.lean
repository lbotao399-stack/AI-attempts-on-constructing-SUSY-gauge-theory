import Su2Thermal.Norm

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TestIntegrable.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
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

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TestBound.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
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

theorem test_empty (r : FixedRegulator) (hm : 0 < m) :
    testIntegral r m 1 Set.univ = 1 := by
  simp only [testIntegral,Measure.restrict_univ,testDensity,
    Pi.one_apply,field_empty,integral_div,← mass_cast,integral_complex_ofReal,
    ← massZ_eq, massZ_cast]
  exact div_self (denominator_ne r m hm)

theorem test_unit_norm (r : FixedRegulator) (hp : 0 < μ) (ht : μ ≤ 1) :
    testNorm r μ 1 = 1 := by
  have h := Presentation.unit r μ
  have hl := (test_total hp ht ht Set.univ ⟨_,h⟩).2.2
  rw [test_empty _ zero_lt_one,norm_one] at hl
  exact le_antisymm (presentation_bounds h) hl

theorem test_product_bound (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    ‖testIntegral r m (P * Q) S‖ ≤ testNorm r μ P * testNorm r μ Q :=
  (test_total hp ht hm S (h.mul g)).2.2.trans (test_mul h g)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TestUnits.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
variable {m : ℝ}

theorem physical_cell (r : FixedRegulator) (f : r.slots → ℂ) :
    r.physicalFieldRow f =
      ((r.spacing : ℂ)^4) • (((r.spacing * Real.sqrt r.spacing : ℝ) : ℂ)⁻¹ • f) := by
  rw [smeared_vector,smul_smul,← Complex.ofReal_pow,← Complex.ofReal_inv,← Complex.ofReal_mul]
  have h := r.spacing_pos
  have hs : r.spacing ^ 2 * Real.sqrt r.spacing =
      r.spacing ^ 4 * (r.spacing * Real.sqrt r.spacing)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff (by positivity)]
    linear_combination r.spacing^3 * Real.sq_sqrt h.le
  rw [hs]

theorem physical_length (r : FixedRegulator) (f : r.slots → ℂ) :
    len (r.physicalFieldRow f) =
      Real.sqrt r.spacing * Real.sqrt (r.spacing ^ 4 * ∑ i, ‖f i‖ ^ 2) := by
  rw [smeared_vector,len_smul,Complex.norm_of_nonneg (mul_nonneg
    (sq_nonneg _) (Real.sqrt_nonneg _)),← len_sq,
    show r.spacing ^ 4 = (r.spacing ^ 2) ^ 2 by ring,
    ← mul_pow,Real.sqrt_sq (mul_nonneg (sq_nonneg _) (len_nonneg _))]
  ring

theorem fixed_word (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) {k : ℕ} (c : r.gaugeConfig → ℂ) (f : Fin k → r.slots → ℂ)
    {C : ℝ} (hc : Measurable c) (hC : 0 ≤ C)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C) :
    ‖testIntegral r m (insertion r c (fun _ => f)) S‖ ≤
      C * (Real.sqrt μ⁻¹)^k * ∏ i, len (f i) := by
  have h := Presentation.word (r := r) (μ := μ) c (fun _ => f) C (fun j => len (f j))
    hc measurable_const hC (fun _ => len_nonneg _) bc (fun _ _ _ => le_rfl)
  refine (test_total hp ht hm S ⟨_,h⟩).2.2.trans ((presentation_bounds h).trans_eq ?_)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]

theorem physical_sites (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) {k : ℕ} (c : r.gaugeConfig → ℂ) (x : Fin k → r.slots)
    {C : ℝ} (hc : Measurable c) (hC : 0 ≤ C)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C) :
    ‖testIntegral r m (insertion r c (fun _ j =>
      ((r.spacing * Real.sqrt r.spacing : ℝ) : ℂ)⁻¹ • (Pi.single (x j) 1 : r.slots → ℂ))) S‖ ≤
      C * (Real.sqrt μ⁻¹)^k * ((r.spacing * Real.sqrt r.spacing)⁻¹)^k := by
  have hs := r.spacing_pos
  simpa only [len_smul,norm_inv,Complex.norm_of_nonneg (show 0 ≤ r.spacing *
    Real.sqrt r.spacing by positivity),slot_length,mul_one,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] using fixed_word hp ht hm S c
      (fun j => ((r.spacing * Real.sqrt r.spacing : ℝ) : ℂ)⁻¹ • (Pi.single (x j) 1 : r.slots → ℂ)) hc hC bc

theorem physical_smeared (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (S : Set r.gaugeConfig) {k : ℕ} (c : r.gaugeConfig → ℂ) (f : Fin k → r.slots → ℂ)
    {C : ℝ} (hc : Measurable c) (hC : 0 ≤ C)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C) :
    ‖testIntegral r m (insertion r c (fun _ j => r.physicalFieldRow (f j))) S‖ ≤
      C * (Real.sqrt μ⁻¹)^k * ((Real.sqrt r.spacing)^k *
        ∏ j, Real.sqrt (r.spacing ^ 4 * ∑ i, ‖f j i‖ ^ 2)) := by
  have h := fixed_word hp ht hm S c (fun j => r.physicalFieldRow (f j)) hc hC bc
  simp only [physical_length,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] at h
  exact h

end Thermal.Su2Construction
end
end
