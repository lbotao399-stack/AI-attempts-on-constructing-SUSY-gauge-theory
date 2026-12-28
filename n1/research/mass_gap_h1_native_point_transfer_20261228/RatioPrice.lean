import D4Bridge.RatioVolume

/-! Choose the input band at a fixed transfer ratio. Its index may depend on that ratio. The cost of the spatial average is independent of both the index and the scale. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {X : ContinuumSector S Λ ι} {O : Set Momentum} {p q : Bool}
    {F : CoreField S.resolution.smooth} {A B : H →L[ℂ] H} {d r R : ℝ} {e : GapScale}

    {m k : ℕ} {C K : ℝ} {D Y : ℝ → H →L[ℂ] H}
theorem diameter_small (e : GapScale) :
    Tendsto (fun E : ℝ => 2*(E*e)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_const_nhds (x := (2:ℝ))).mul
      ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul_const (e:ℝ))
  · filter_upwards [self_mem_nhdsWithin] with E he using
      mul_pos (by norm_num) (mul_pos he e.property.1)

theorem ratio_index (e : GapScale) {s : ℝ} (hs : 0 < s) :
    ∃ n : ℕ, ∀ E : ℝ, 0 < E → (E*e)/(s*E) ≤ (1+(n:ℝ))*e := by
  obtain ⟨n,hn⟩ := exists_nat_gt s⁻¹
  refine ⟨n,fun E he => ?_⟩
  rw [show (E*e)/(s*E) = s⁻¹ * e by field_simp; ring]
  exact mul_le_mul_of_nonneg_right (by linarith) e.property.1.le

theorem ratio_price (w : WardLocality X.fields) {s : ℝ} (hs : 0 < s) (hR : 0 < R)
    (h : SliceGrowth Y m C) (a : SliceApprox X e r true Y)
    (b : ContDiffBump (0:ℝ)) (n : ℕ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), ∀ v : H,
      ‖∫ y, boxKernel spatialKernel (boostWidths (s*E) (R*(s*E*e))) 0 y •
        S.transport (spaceVector y)
          (timeAverage b (actualTimeBand S ((1+(n:ℝ))*e) ((e:ℝ)⁻¹ • axis 0))
            (Y (1+(n:ℝ))))
          (S.read (actualTransverseCropSymbol ((1+(n:ℝ))*e)
            (mul_nonneg (by positivity) e.property.1.le)
            (-(E*e)) (E*e) (-(E*e)) (E*e)) v)‖ ≤
        (√(inputCost X m C b * ratioCost (r+b.rOut) R) * (s*E)) * ‖v‖ := by
  have hp := mul_nonneg (inputCost_nonneg X m C b) (ratioCost_nonneg (r+b.rOut) hR)
  filter_upwards [self_mem_nhdsWithin,
    (diameter_small e).eventually (mean_refined w h a b n)] with E hE he
  change 0 < E at hE
  have ht := mul_pos hs hE
  have hw := boost_widths_pos ht (mul_pos hR (mul_pos ht e.property.1))
  have hg := boxKernel_integrable spatialKernel hw 0
  intro v
  have hn : E*e - (-(E*e)) ≤ 2*(E*e) := by linarith
  have t := he _ _ _ _ hn hn _ (boxKernel_cont _ _ _) hg.1 hg.2 v
  rw [ratio_kernel e (r+b.rOut) hR ht] at t
  apply le_of_sq_le_sq (t.trans_eq ?_) (by positivity)
  simp only [mul_pow,Real.sq_sqrt hp]
  ring

#print axioms XuGap.NativeSchwartz.diameter_small
#print axioms XuGap.NativeSchwartz.ratio_index
#print axioms XuGap.NativeSchwartz.ratio_price
end XuGap.NativeSchwartz
