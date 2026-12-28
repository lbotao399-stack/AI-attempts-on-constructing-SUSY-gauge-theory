import D4Bridge.JointBox
import XuGap.ActualTimeBandUndo
import XuGap.ActualTimeSpatialIntegral
import XuGap.PairSlice

/-! On a finite band the right column is the ordinary time average. The same identity then passes through the two approximation limits. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H}
    {F G : CoreField S.resolution.smooth}
    {e : GapScale} {m k : ℕ} {C K : ℝ} {D : ℝ → H →L[ℂ] H} {U : ℕ → ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem output_transport (S : JointSpectrum H) (d : ℝ) (x : Momentum) (T : H →L[ℂ] H) :
    S.cut d * S.transport x T = S.transport x (S.cut d * T) := by
  have hx : Commute (S.move x) (S.cut d) := S.U_cut _ _
  rw [S.transport_apply,S.transport_apply,← mul_assoc,← mul_assoc,hx.symm.eq]
  simp only [mul_assoc]

theorem smear_output (F : CoreField S.resolution.smooth) (e : GapScale)
    (h : SliceGrowth (F.corner e) m C)
    (a : ActualSeminormRegular S F.act) (b : ContDiffBump (0:ℝ)) (n : ℕ) :
    S.cut ((1+(n:ℝ))*e) * tableRight S e h (timeBump b) (n+1) =
      timeAverage b (actualTimeBand S ((1+(n:ℝ))*e) ((e:ℝ)⁻¹ • axis 0))
        (F.corner e (1+(n:ℝ))) := by
  have hd : 0 ≤ (1+(n:ℝ))*e := mul_nonneg (by positivity) e.property.1.le
  have hi := timeAverage_integrable b (moving_input_cont a e hd)
  rw [smear_input F e h a b n,timeAverage_apply b (actualTimeBand_cont S _ hd _)]
  let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (S.cut ((1+(n:ℝ))*e))
  change L (∫ t, b.normed volume t • (F.atTime e t).inputOp ((1+(n:ℝ))*e)) = _
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with t
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul,actualTimeBand_matches _ _ _ _ _ (F.corner_nested e le_rfl)]
  congr 1
  change S.cut _ * ((S.shiftSymmetry (scaledPosition e t 0)).map F).inputOp _ = _
  rw [mapped_input,output_transport,scaledPosition,actualJointVector_time_space,
    map_zero,add_zero,smul_comm]
  rfl

theorem output_limit_mean (h : SliceGrowth D m C)
    (a : ∀ i, SliceGrowth (U i) k K) (u : MatrixLimit U D atTop)
    (e : GapScale) (b : ContDiffBump (0:ℝ)) (n : ℕ)
    (eq : ∀ i, S.cut ((1+(n:ℝ))*e) * tableRight S e (a i) (timeBump b) (n+1) =
      timeAverage b (actualTimeBand S ((1+(n:ℝ))*e) ((e:ℝ)⁻¹ • axis 0))
        (U i (1+(n:ℝ)))) :
    S.cut ((1+(n:ℝ))*e) * tableRight S e h (timeBump b) (n+1) =
      timeAverage b (actualTimeBand S ((1+(n:ℝ))*e) ((e:ℝ)⁻¹ • axis 0))
        (D (1+(n:ℝ))) := by
  have ht := (tableRight_limit S e h a u (timeBump b) (n+1)).const_mul
    (S.cut ((1+(n:ℝ))*e))
  simp_rw [eq] at ht
  exact tendsto_nhds_unique ht ((timeAverage b _).continuous.continuousAt.tendsto.comp (u n))

#print axioms XuGap.NativeSchwartz.output_transport
#print axioms XuGap.NativeSchwartz.smear_output
#print axioms XuGap.NativeSchwartz.output_limit_mean
end XuGap.NativeSchwartz
