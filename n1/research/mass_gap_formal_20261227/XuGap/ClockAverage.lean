import XuGap.RescaledDomain

/-!
# The spatial convolution and its time orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem JointSpectrum.slice_select (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) :
    (S.rescale e).resolution.band j * S.sliceWave e j t x = S.sliceWave e j t x := by
  change S.read (fun p => sliceSymbol j (rescaledMomentum e p)) * S.read (scaledSymbol e j t x) = _
  rw [← S.mul ((slice_bounded j).rescale e) (scaledSymbol_bounded _ _ _ _)]
  apply congrArg S.read
  funext p
  unfold scaledSymbol sliceSymbol
  split <;> simp

def clockOperator {j k : ℕ} (a : SliceClock j) (b : SliceClock k) (t : ℝ) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ((ContinuousLinearMap.mul ℂ _).flip (b.group S (-t))).comp
    (ContinuousLinearMap.mul ℂ _ (a.group S t))

theorem clockOperator_apply {j k : ℕ} (a : SliceClock j) (b : SliceClock k) (t : ℝ)
    (X : H →L[ℂ] H) : clockOperator S a b t X = clockMotion S a b X t := rfl

variable [CompleteSpace H] (D : ℝ → H →L[ℂ] H) (b : ContDiffBump (0:Spatial))
  (e : GapScale) (j k : ℕ)

theorem spatialAverage_motion (t : ℝ) :
    spatialAverage S D b e j k t = clockMotion S (scaledClock e j) (scaledClock e k)
      (spatialAverage S D b e j k 0) t := by
  rw [← clockOperator_apply,spatialAverage,spatialAverage,
    ← ContinuousLinearMap.integral_comp_comm _ (spatialAverage_integrable S D b e j k 0)]
  apply integral_congr_ae
  filter_upwards with x
  rw [(clockOperator S (scaledClock e j) (scaledClock e k) t).map_smul_of_tower (b.normed volume x),
    clockOperator_apply,spatialBlock_motion S D e j k t]

theorem spatialAverage_left (t : ℝ) :
    (S.rescale e).resolution.band j * spatialAverage S D b e j k t = spatialAverage S D b e j k t := by
  let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) ((S.rescale e).resolution.band j)
  change L (spatialAverage S D b e j k t) = _
  rw [spatialAverage,← L.integral_comp_comm (spatialAverage_integrable S D b e j k t)]
  apply integral_congr_ae
  filter_upwards with x
  rw [L.map_smul_of_tower (b.normed volume x)]
  change _ • ((S.rescale e).resolution.band j * spatialBlock S D e j k t x) = _
  rw [spatialBlock,← mul_assoc,← mul_assoc,S.slice_select]

#print axioms XuGap.JointSpectrum.slice_select
#print axioms XuGap.clockOperator_apply
#print axioms XuGap.spatialAverage_motion
#print axioms XuGap.spatialAverage_left

end XuGap
