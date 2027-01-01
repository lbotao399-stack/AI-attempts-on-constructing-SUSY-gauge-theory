import Su2Construction.WickWordCost
import Su2Construction.ChartProduct

/-! The norm still takes the infimum over every presentation, even
ones with cancellations between terms above the requested degree. -/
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

end XuGap.Su2Construction
end
