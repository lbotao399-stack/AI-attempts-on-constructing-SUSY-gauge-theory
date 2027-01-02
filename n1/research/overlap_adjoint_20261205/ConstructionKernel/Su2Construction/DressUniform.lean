import Su2Construction.DressNorm

/-! One choice of depth for every box, source and mass in the given
bounds. Changes to the normalized pairing and its negative part are
estimated without any reflection-positivity assumption. -/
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

variable {d : ℕ} {A B : r.gaugeConfig → Op r.geometry.n} {b : ℝ}


theorem dress_polynomial_uniform (d : ℕ) (C : ℝ)
    (hp : 0 < μ) (ht : μ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ (r : FixedRegulator) (m : ℝ), μ ≤ m →
      ∀ (P : SourcePolynomial r), finiteTest r μ P → degreeAtMost r d P →
      testNorm r μ P ≤ C →
      let X := dressSource r overlap P
      let Y := dressSource r (partialOverlap p) P
      finiteTest r μ X ∧ finiteTest r μ Y ∧
      testNorm r μ (X-Y) < ε ∧
      (∀ S : Set r.gaugeConfig, ‖testIntegral r m X S - testIntegral r m Y S‖ < ε) ∧
      (∀ z : ℂ, ‖z‖ = 1 → testNorm r μ (chart r z X - chart r z Y) < ε) ∧
      ‖timePair r m X X - timePair r m Y Y‖ < ε ∧
      |max 0 (-(timePair r m X X).re) - max 0 (-(timePair r m Y Y).re)| < ε := by
  let u := fun p : ℕ => (1+256*(1023/1024:ℝ)^p)^d
  have hu : Tendsto u atTop (𝓝 1) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1023/1024:ℝ))
      (by norm_num) (by norm_num)
    simpa only [mul_zero,add_zero,one_pow] using
      ((h.const_mul 256).const_add 1).pow d
  have ha : Tendsto (fun p => (u p-1)*C) atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul] using (hu.sub_const 1).mul_const C
  have hc : Tendsto (fun p => contactCost μ d * ((u p-1)*C)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.const_mul (contactCost μ d)
  have hv : Tendsto (fun p => (u p-1)*C*(C+u p*C)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ha.mul ((hu.mul_const C).const_add C)
  obtain ⟨p₀,hp₀⟩ := eventually_atTop.1 (((ha.eventually (gt_mem_nhds hε)).and
    (hc.eventually (gt_mem_nhds hε))).and (hv.eventually (gt_mem_nhds hε)))
  refine ⟨p₀,fun p h r m hm P f hd hb => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hp₀ p h
  let X := dressSource r overlap P
  let Y := dressSource r (partialOverlap p) P
  obtain ⟨fx,hx⟩ := dress_contraction f
  obtain ⟨fy,he,hy⟩ := dress_difference f hd p
  have h₀ : 1 ≤ u p := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hh := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h₀)
  have e : testNorm r μ (X-Y) ≤ (u p-1)*C := he.trans hh
  have hx' : testNorm r μ X ≤ C := hx.trans hb
  have hy' : testNorm r μ Y ≤ u p*C :=
    hy.trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans h₀))
  have h₄ : testNorm r μ (X-Y) * (testNorm r μ X + testNorm r μ Y) < ε :=
    lt_of_le_of_lt (mul_le_mul e (add_le_add hx' hy')
      (add_nonneg (test_nonneg _ _ _) (test_nonneg _ _ _)) ((test_nonneg _ _ _).trans e)) h₃
  refine ⟨fx,fy,lt_of_le_of_lt e h₁,fun S => lt_of_le_of_lt
    ((integral_difference hp ht hm S fx fy).trans e) h₁,fun z hz =>
    lt_of_le_of_lt ((dress_chart_norm hp f hd p z hz).trans
      (mul_le_mul_of_nonneg_left hh (cost_nonneg hp.le _))) h₂,?_,
    lt_of_le_of_lt (defect_difference hp ht hm fx fy) h₄⟩
  rw [mul_add,mul_comm (testNorm r μ (X-Y)) (testNorm r μ Y)] at h₄
  exact lt_of_le_of_lt (pair_difference hp ht hm fx fx fy fy) h₄

end XuGap.Su2Construction
end
