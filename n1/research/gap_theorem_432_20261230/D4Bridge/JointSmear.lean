import D4Bridge.InputTable
import D4Bridge.JointInputs
import D4Bridge.PolynomialRegions
import D4Bridge.RightMotion
import XuGap.PolynomialSmear

/-! Identify the smoothed entries of a polynomial on a whole input band.
A real time bump preserves the pairing and only enlarges the radius
by the support of the bump. -/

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

theorem moving_input_cont (h : ActualSeminormRegular S F.act)
    (e : GapScale) {d : ℝ} (hd : 0 ≤ d) :
    Continuous (fun t => (F.atTime e t).inputOp d) := by
  have hc : Continuous (fun t => scaledPosition e t 0) :=
    (jointVector.continuous.comp (continuous_id.prodMk continuous_const)).const_smul (e:ℝ)⁻¹
  exact (mapped_continuous h hd).comp hc

theorem smear_input (F : CoreField S.resolution.smooth) (e : GapScale)
    {m : ℕ} {C : ℝ} (h : SliceGrowth (F.corner e) m C)
    (a : ActualSeminormRegular S F.act) (b : ContDiffBump (0:ℝ)) (n : ℕ) :
    tableRight S e h (timeBump b) (n+1) =
      ∫ t, b.normed volume t • (F.atTime e t).inputOp ((1+(n:ℝ))*e) := by
  have hd : 0 ≤ (1+(n:ℝ))*e := mul_nonneg (by positivity) e.property.1.le
  have hi : Integrable (fun t => b.normed volume t •
      (F.atTime e t).inputOp ((1+(n:ℝ))*e)) := (b.continuous_normed.smul
    (moving_input_cont a e hd)).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.smul_right (μ:=volume)
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.integral_apply hi]
  change ((F.testField e h).smear (timeBump b) ((S.sliceIn e (n+1)).includeBand v) : H) = _
  simp_rw [_root_.smul_apply,CoreField.input_value,← S.sliceIn_value,
    S.sliceIn_sum,map_sum,Submodule.coe_sum,Finset.smul_sum,F.test_right]
  simp_rw [CoreField.intervalMean]
  rw [← integral_finsetSum _ (fun k _ => F.interval_integrable e k v (timeBump b))]
  · apply integral_congr_ae
    filter_upwards with t
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show timeBump b t = (b.normed volume t : ℂ) from rfl,Complex.coe_smul]
    rfl

theorem smear_joint (a : LocalCorePair X.fields (columnBall e r 0) p F)
    {m : ℕ} {C : ℝ} (h : SliceGrowth (F.corner e) m C)
    (b : ContDiffBump (0:ℝ)) (n : ℕ) :
    inputPair X (columnBall e (r+b.rOut) 0) p ((1+(n:ℝ))*e)
      (tableRight S e h (timeBump b) (n+1))
      (tableRight S e h.star (timeBump b) (n+1)) := by
  have h' : SliceGrowth (F.reverse.corner e) m C := F.corner_star e ▸ h.star
  have heq {D G : ℝ → H →L[ℂ] H} (hv : D = G) (u : SliceGrowth D m C) (v : SliceGrowth G m C) :
      tableRight S e u = tableRight S e v := by subst G; rfl
  have hd : 0 ≤ (1+(n:ℝ))*e := mul_nonneg (by positivity) e.property.1.le
  have ka := poly_regular a.1
  have kb : ActualSeminormRegular S F.reverse.act := poly_regular a.2
  rw [heq (F.corner_star e) h.star h',smear_input F e h ka,smear_input F.reverse e h' kb]
  refine inputPair_integral ?_ (b.continuous_normed.smul (moving_input_cont ka e hd))
    (b.continuous_normed.smul (moving_input_cont kb e hd))
    b.hasCompactSupport_normed.smul_right b.hasCompactSupport_normed.smul_right
  intro t
  let P := polynomialInputs X (columnBall e (r+b.rOut) 0) p ((1+(n:ℝ))*e)
  by_cases ht : b.normed volume t = 0
  · rw [ht,zero_smul,zero_smul]
    exact P.zero_mem
  have sub := columnBall_shift e b (le_refl (r+b.rOut)) 0 ht
  have q : LocalCorePair X.fields (columnBall e (r+b.rOut) 0) p (F.atTime e t) :=
    ⟨(poly_shift a.1 _).enlarge sub,(poly_shift a.2 _).enlarge sub⟩
  exact P.smul_mem (b.normed volume t) (show
    ((F.atTime e t).inputOp ((1+(n:ℝ))*e),(F.atTime e t).reverse.inputOp ((1+(n:ℝ))*e))
      ∈ P from ⟨_,q,rfl⟩)

end XuGap.NativeSchwartz
