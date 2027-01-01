import Su2Construction.DressTelescope
import Su2Construction.PairDifference
import Su2Construction.ChartNorm

/-! The bounds are uniform before evaluating a word and after the
actual normalization. Limiting the hopping radius requires no limit
interchange with either the gauge integral or the volume. -/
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

variable {n k : ℕ} [NeZero n]
variable {c : r.gaugeConfig → ℂ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
  {C : ℝ} {L : Fin k → ℝ}


theorem degreeAtMost.sub {d : ℕ} (h : degreeAtMost r d P) (g : degreeAtMost r d Q) :
    degreeAtMost r d (P-Q) := by
  intro U hu
  change degreeCut _ d (P U - Q U) = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (h U hu) (g U hu)

theorem chart_difference {d : ℕ} (hp : 0 < μ) (z : ℂ) (hz : ‖z‖ = 1)
    (h : finiteTest r μ P) (g : finiteTest r μ Q)
    (hd : degreeAtMost r d P) (gd : degreeAtMost r d Q) :
    testNorm r μ (chart r z P - chart r z Q) ≤
      contactCost μ d * testNorm r μ (P-Q) := by
  have he : chart r z (P-Q) = chart r z P - chart r z Q := by
    funext U
    exact (wick r.geometry.n z).map_sub (P U) (Q U)
  rw [← he]
  exact (chart_continuous_degree hp z hz (h.sub g) (hd.sub gd)).2

theorem dressed_chart_error (w : WordBounds r c f C L) (hp : 0 < μ) (d : ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    testNorm r μ (chart r z (dressed r c f overlap) -
      chart r z (dressed r c f (partialOverlap d))) ≤
    contactCost μ k * (C * (Real.sqrt μ⁻¹)^k * (∏ j, L j) * ((1+256*(1023/1024:ℝ)^d)^k - 1)) := by
  have hd (A) : degreeAtMost r k (dressed r c f A) := word_degree _ _ le_rfl
  exact (chart_difference hp z hz ⟨_,w.dress (overlap_bound r)⟩
    ⟨_,w.dress (partial_bound r d)⟩ (hd _) (hd _)).trans
    (mul_le_mul_of_nonneg_left (presentation_bounds (dress_error w μ d))
      (cost_nonneg hp.le k))

theorem dress_uniform (k : ℕ) (C : ℝ) (L : Fin k → ℝ) (hp : 0 < μ) (ht : μ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (r : FixedRegulator) (m : ℝ), μ ≤ m →
      ∀ (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ),
      WordBounds r c f C L →
      let P := dressed r c f overlap
      let Q := dressed r c f (partialOverlap d)
      testNorm r μ (P-Q) < ε ∧
      (∀ S : Set r.gaugeConfig, ‖testIntegral r m P S - testIntegral r m Q S‖ < ε) ∧
      (∀ z : ℂ, ‖z‖ = 1 → testNorm r μ (chart r z P - chart r z Q) < ε) ∧
      ‖timePair r m P P - timePair r m Q Q‖ < ε ∧
      |max 0 (-(timePair r m P P).re) - max 0 (-(timePair r m Q Q).re)| < ε := by
  let b := C * (Real.sqrt μ⁻¹)^k * ∏ j, L j
  let u := fun d : ℕ => (1 + 256*(1023/1024:ℝ)^d)^k
  have hu : Tendsto u atTop (𝓝 1) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1023/1024:ℝ))
      (by norm_num) (by norm_num)
    simpa only [mul_zero,add_zero,one_pow] using
      (tendsto_const_nhds (x:=(1:ℝ)) |>.add (hh.const_mul 256)).pow k
  have ha : Tendsto (fun d => b*(u d-1)) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (hu.sub_const 1).const_mul b
  have hc : Tendsto (fun d => contactCost μ k * (b*(u d-1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul (contactCost μ k)
  have hv : Tendsto (fun d => b*(u d-1)*(b+b*u d)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ha.mul ((hu.const_mul b).const_add b)
  obtain ⟨d₀,hd⟩ := eventually_atTop.1 (((ha.eventually (gt_mem_nhds hε)).and
    (hc.eventually (gt_mem_nhds hε))).and (hv.eventually (gt_mem_nhds hε)))
  refine ⟨d₀,fun d h r m hm c f w => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hd d h
  let P := dressed r c f overlap
  let Q := dressed r c f (partialOverlap d)
  have p : Presentation r μ P b := by
    simpa only [one_pow,mul_one] using w.dress (μ:=μ) (overlap_bound r)
  have q : Presentation r μ Q (b*u d) := w.dress (partial_bound r d)
  have fp : finiteTest r μ P := ⟨_,p⟩
  have fq : finiteTest r μ Q := ⟨_,q⟩
  have e : testNorm r μ (P-Q) ≤ b*(u d-1) := presentation_bounds (dress_error w μ d)
  have h₄ : testNorm r μ (P-Q) * (testNorm r μ P + testNorm r μ Q) < ε :=
    lt_of_le_of_lt (mul_le_mul e (add_le_add (presentation_bounds p) (presentation_bounds q))
      (add_nonneg (test_nonneg _ _ _) (test_nonneg _ _ _)) ((test_nonneg _ _ _).trans e)) h₃
  refine ⟨lt_of_le_of_lt e h₁,fun S => lt_of_le_of_lt
    ((integral_difference hp ht hm S fp fq).trans e) h₁,fun z hz =>
    lt_of_le_of_lt (dressed_chart_error w hp d z hz) h₂,?_,
    lt_of_le_of_lt (defect_difference hp ht hm fp fq) h₄⟩
  rw [mul_add,mul_comm (testNorm r μ (P-Q)) (testNorm r μ Q)] at h₄
  exact lt_of_le_of_lt (pair_difference hp ht hm fp fp fq fq) h₄

end XuGap.Su2Construction
end
