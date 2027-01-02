import Su2Thermal.Wick

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/ChartProduct.lean at c57c87469. -/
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
open Torus
variable {n : Shape} {k : ℕ}
variable (r : FixedRegulator) (P Q R : SourcePolynomial r)

theorem chart_cancel (z : ℂ) : chart r (-z) (chart r z P) = P :=
  funext fun _ => wick_cancel z _

theorem chart_insert : chart r 1 (chart r (-1) P) = P := by
  simpa only [neg_neg] using chart_cancel r P (-1)

theorem chart_injective (z : ℂ) : Function.Injective (chart r z) :=
  (show Function.LeftInverse (chart r (-z)) (chart r z) from fun _ => chart_cancel _ _ _).injective

theorem product_read : chart r 1 (composeChart r P Q) = chart r 1 P * chart r 1 Q :=
  chart_insert _ _

theorem product_insert : composeChart r (chart r (-1) P) (chart r (-1) Q) =
    chart r (-1) (P*Q) := by
  rw [composeChart,chart_insert,chart_insert]

theorem product_associative :
    composeChart r (composeChart r P Q) R = composeChart r P (composeChart r Q R) := by
  apply chart_injective r 1
  simp only [product_read,mul_assoc]

theorem product_pair (u v : SourceRow r) (U : r.gaugeConfig) :
    composeChart r (fun V => gen (u V)) (fun V => gen (v V)) U =
      gen (u U) * gen (v U) + contactForm r.geometry.n (u U) (v U) • (1 : Bra r.slots) := by
  simp only [composeChart,chart,Pi.mul_apply,wick_letter,wick_pair,neg_one_mul,neg_smul,
    sub_neg_eq_add]

theorem product_move (τ : Move r.geometry.n) :
    moveSource r τ (composeChart r P Q) = composeChart r (moveSource r τ P) (moveSource r τ Q) := by
  unfold composeChart
  rw [chart_move]
  have h : moveSource r τ (chart r 1 P * chart r 1 Q) =
      moveSource r τ (chart r 1 P) * moveSource r τ (chart r 1 Q) :=
    funext fun _ => map_mul _ _ _
  rw [h,chart_move,chart_move]

theorem product_reflected :
    reflected r (composeChart r P Q) = composeChart r (reflected r Q) (reflected r P) := by
  simp only [composeChart,chart_reflected,star_neg,star_one,reflected_mul]

theorem product_evaluation (m : ℝ) (S : Set r.gaugeConfig) :
    testIntegral r m (chart r 1 (composeChart r (chart r (-1) P) (chart r (-1) Q))) S =
      testIntegral r m (P * Q) S := by rw [product_read,chart_insert,chart_insert]

theorem pairing_evaluation (m : ℝ) :
    testIntegral r m (chart r 1 (composeChart r (reflected r (chart r (-1) P))
      (chart r (-1) Q))) Set.univ = timePair r m P Q := by
  rw [product_read,chart_reflected,star_neg,star_one,chart_insert,chart_insert]
  rfl

variable {r P Q}

theorem product_bound {m : ℝ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (h : finiteTest r μ (chart r 1 P)) (g : finiteTest r μ (chart r 1 Q)) :
    chartNorm r μ (composeChart r P Q) ≤ chartNorm r μ P * chartNorm r μ Q ∧
    ‖testIntegral r m (chart r 1 (composeChart r (reflected r P) Q)) Set.univ‖ ≤
      chartNorm r μ P * chartNorm r μ Q := by
  simp only [chartNorm,product_read,show chart r 1 (reflected r P) =
    reflected r (chart r 1 P) by rw [chart_reflected,star_one]]
  exact ⟨test_mul h g,pairing_bound hp ht hm h g⟩

theorem chart_isometry (s : ℤ) :
    chartNorm r μ (timeShift r s P) = chartNorm r μ P ∧
    chartNorm r μ (reflected r P) = chartNorm r μ P := by
  unfold chartNorm
  constructor
  · rw [timeShift,← chart_move]
    exact time_isometry _ _ _
  · have h := reflected_isometry (chart r 1 P) μ
    rwa [chart_reflected,star_one] at h

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DegreeCost.lean at c57c87469. -/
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
variable {k d : ℕ}

theorem cut_word (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) (d : ℕ) :
    cutSource r d (insertion r c f) = if k ≤ d then insertion r c f else 0 := by
  funext U
  simp only [cutSource,insertion,map_smul,cut_blade]
  split
  · rfl
  · simp

theorem word_degree (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ)
    (hk : k ≤ d) : degreeAtMost r d (insertion r c f) := by
  unfold degreeAtMost
  rw [cut_word,if_pos hk]
  exact fun _ _ => rfl

theorem all_degrees (r : FixedRegulator) (P : SourcePolynomial r) :
    degreeAtMost r (Fintype.card r.slots) P := by
  intro U _
  refine blade_span (P U) (fun p => degreeCut r.slots (Fintype.card r.slots) p = p) ?_ ?_ ?_
  · intro k f
    rw [cut_blade]
    split
    · rfl
    · exact (high_blade (by omega) f).symm
  · intro z x h
    rw [map_smul,h]
  · intro x y hx hy
    rw [map_add,hx,hy]

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/WickWordCost.lean at c57c87469. -/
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
variable {k : ℕ}

theorem measurable_contact (u v : SourceRow r) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun U => contactForm r.geometry.n (u U) (v U)) := by
  simp only [contact_read,dotProduct]
  have hw : Measurable (fun U => u U ᵥ* (-charge⁻¹ : Op r.geometry.n)) :=
    (continuous_id.matrix_vecMul (continuous_const (y := (-charge⁻¹ : Op r.geometry.n)))).measurable.comp hu
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_iff.mp hw i).mul
    (measurable_pi_iff.mp hv i)

theorem chart_expansion (z : ℂ) (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin (k+2) → r.slots → ℂ) :
    chart r z (insertion r c f) =
      (fun U => gen (f U 0)) *
        chart r z (insertion r c (fun U (i : Fin (k+1)) => f U i.succ)) -
      z • ∑ j : Fin (k+1), chart r z (insertion r
        (fun U => c U * ((-1:ℂ)^j.val * contactForm r.geometry.n (f U 0) (f U j.succ)))
        (fun U i => f U (j.succAbove i).succ)) := by
  funext U
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,Finset.sum_apply,chart,insertion,
    map_smul,wick_expansion,smul_sub,Algebra.mul_smul_comm]
  rw [smul_comm (c U) z,Finset.smul_sum]
  simp only [smul_smul]

theorem wick_word_cost (hp : 0 < μ) (z : ℂ) (hz : ‖z‖ = 1)
    (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ)
    (C : ℝ) (L : Fin k → ℝ) (hc : Measurable c) (hf : Measurable f)
    (hC : 0 ≤ C) (hL : ∀ i, 0 ≤ L i)
    (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C)
    (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (f U i) ≤ L i) :
    Presentation r μ (chart r z (insertion r c f))
      (contactCost μ k * (C * ∏ i, (Real.sqrt μ⁻¹ * L i))) := by
  induction k using Nat.strong_induction_on generalizing c C with
  | h k ih =>
    match k with
    | 0 =>
      rw [contactCost,one_mul]
      exact (Presentation.word c f C L hc hf hC hL bc bf).agree fun U _ => by
        simp only [insertion,chart,blade_nil,map_smul,wick_one]
    | 1 =>
      rw [contactCost,one_mul]
      exact (Presentation.word c f C L hc hf hC hL bc bf).agree fun U _ => by
        simp only [insertion,chart,map_smul,wick_single]
    | k+2 =>
      rw [chart_expansion,← cost_split]
      refine Presentation.sub (.mul (.letter (fun U => f U 0) _ (measurable_pi_iff.mp hf _)
        (hL _) (fun U ha => bf U ha _)) ?_) ?_
      · exact ih (k+1) (by omega) c _ C _ hc (measurable_pi_iff.mpr fun i =>
          measurable_pi_iff.mp hf i.succ) hC (fun i => hL i.succ) bc
          (fun U ha i => bf U ha i.succ)
      · have hs : ∀ {X : SourcePolynomial r} {b}, Presentation r μ X b →
            Presentation r μ (z • X) b := fun h => by simpa only [hz,one_mul] using h.smul z
        apply hs
        refine Presentation.sum _ _ _ fun j _ => ?_
        rw [← pair_cost hp C L j]
        refine ih k (by omega) _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
        · exact hc.mul (measurable_const.mul (measurable_contact _ _
            (measurable_pi_iff.mp hf 0) (measurable_pi_iff.mp hf j.succ)))
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mp hf (j.succAbove i).succ
        · exact mul_nonneg hC (mul_nonneg (hL _) (hL _))
        · exact fun _ => hL _
        · intro U ha
          rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
          exact mul_le_mul (bc U ha) ((contact_length _ _ r.geometry.even).trans
            (mul_le_mul (bf U ha 0) (bf U ha j.succ) (len_nonneg _) (hL 0)))
              (norm_nonneg _) hC
        · exact fun U ha i => bf U ha _

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/ChartNorm.lean at c57c87469. -/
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
variable {d : ℕ}

theorem chart_cut_cost (hp : 0 < μ) (z : ℂ) (hz : ‖z‖ = 1)
    (h : Presentation r μ P s) (d : ℕ) :
    Presentation r μ (chart r z (cutSource r d P)) (contactCost μ d * s) := by
  induction h with
  | zero =>
    rw [mul_zero,show chart r z (cutSource r d 0) = 0 by funext U; simp [chart,cutSource]]
    exact .zero
  | add _ _ ha hb =>
    rw [mul_add]
    exact (ha.add hb).agree fun U _ => by simp [chart,cutSource]
  | agree he _ ih => exact ih.agree fun U hu => by rw [chart,chart,cutSource,cutSource,he U hu]
  | @word k c f C L hc hf hC hL bc bf =>
    have h0 := (Presentation.word (r:=r) (μ:=μ) c f C L hc hf hC hL bc bf).nonneg
    rw [cut_word]
    split
    · exact (wick_word_cost hp z hz c f C L hc hf hC hL bc bf).weaken
        (mul_le_mul_of_nonneg_right (cost_mono hp.le (by assumption)) h0)
    · rw [show chart r z 0 = 0 by funext U; simp [chart]]
      exact Presentation.zero.weaken (mul_nonneg (cost_nonneg hp.le _) h0)

theorem chart_continuous_degree (hp : 0 < μ) (z : ℂ) (hz : ‖z‖ = 1)
    (h : finiteTest r μ P) (hd : degreeAtMost r d P) :
    finiteTest r μ (chart r z P) ∧
      testNorm r μ (chart r z P) ≤ contactCost μ d * testNorm r μ P := by
  have hh (s : ℝ) (hs : Presentation r μ P s) :
      Presentation r μ (chart r z P) (contactCost μ d * s) :=
    (chart_cut_cost hp z hz hs d).agree fun U hu => congrArg (wick r.geometry.n z) (hd U hu)
  refine ⟨?_,le_test_mul h (cost_nonneg hp.le _) fun s hs => presentation_bounds (hh _ hs)⟩
  obtain ⟨s,hs⟩ := h
  exact ⟨_,hh s hs⟩

theorem chart_finite (hp : 0 < μ) (z : ℂ) (hz : ‖z‖ = 1) (h : finiteTest r μ P) :
    finiteTest r μ (chart r z P) :=
  (chart_continuous_degree hp z hz h (all_degrees r P)).1

theorem chart_separation (hp : 0 < μ) (ht : μ ≤ 1) (h : finiteTest r μ P) :
    chartNorm r μ P = 0 ↔ sameSource r P 0 := by
  rw [chartNorm,test_separates (chart_finite hp 1 norm_one h) hp ht]
  constructor
  · intro he U hu
    exact (wick _ (1:ℂ)).injective ((he U hu).trans (map_zero _).symm)
  · intro he U hu
    rw [chart,he U hu,Pi.zero_apply,map_zero]

theorem chart_product_finite (hp : 0 < μ) (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    finiteTest r μ (composeChart r P Q) :=
  chart_finite hp _ (by simp : ‖(-1:ℂ)‖ = 1)
    ((chart_finite hp _ norm_one h).mul (chart_finite hp _ norm_one g))

theorem chart_pair_bound {m : ℝ} {d' : ℕ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (h : finiteTest r μ P) (g : finiteTest r μ Q)
    (hd : degreeAtMost r d P) (he : degreeAtMost r d' Q) :
    ‖testIntegral r m (chart r 1 (composeChart r (reflected r P) Q)) Set.univ‖ ≤
      (contactCost μ d * testNorm r μ P) * (contactCost μ d' * testNorm r μ Q) := by
  obtain ⟨h1,h2⟩ := chart_continuous_degree hp 1 norm_one h hd
  obtain ⟨g1,g2⟩ := chart_continuous_degree hp 1 norm_one g he
  exact (product_bound hp ht hm h1 g1).2.trans
    (mul_le_mul h2 g2 (test_nonneg _ _ _) (mul_nonneg (cost_nonneg hp.le _) (test_nonneg _ _ _)))

end Thermal.Su2Construction
end
end
