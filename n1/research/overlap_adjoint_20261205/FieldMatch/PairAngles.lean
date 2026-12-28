import CutContinuity

/-!
# The angular field on both external energy bands

Order the two equal scalars in Euclidean time. The argument supplied to
the middle multiplier is the positive time difference and the spatial
displacement from the later site to the earlier one. The two choices
of order on the equator agree almost everywhere as angular functions.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F)

def pair_position (t : ℝ) (w : Momentum) :=
  splitPosition (Real.exp (-t) • (if w 0 < 0 then -w else w))

theorem position_measurable (t : ℝ) : Measurable (pair_position t) := by
  apply splitPosition_continuous.measurable.comp
  exact measurable_const.smul (Measurable.ite
    (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).measurable measurable_const)
    measurable_id.neg measurable_id)

theorem position_time (t : ℝ) (w : Momentum) :
    (pair_position t w).1 = Real.exp (-t) * |w 0| := by
  unfold pair_position splitPosition
  by_cases h : w 0 < 0
  · rw [if_pos h,abs_of_neg h]
    rfl
  rw [if_neg h,abs_of_nonneg (le_of_not_gt h)]
  rfl

theorem time_separation (t : ℝ) : ∀ᵐ w ∂direction_law, (pair_position t w).1 ≠ 0 := by
  filter_upwards [direction_support] with w hw
  rw [position_time]
  exact mul_ne_zero (Real.exp_ne_zero _) (abs_ne_zero.mpr hw.2)

theorem ordered_continuous (φ : V) (d e : ℝ) :
    Continuous (fun x => ordered_pair C φ x d e) := by
  have hl : J.cut e * C.full φ e = C.full φ e := by
    have h := point_supported C φ e
    have a := congrArg (J.cut e * ·) h
    dsimp only at a
    rw [← mul_assoc,← mul_assoc,J.nested le_rfl,h] at a
    exact a.symm
  have a := ((((continuous_end J d).mul (continuous_const (y := C.full φ e))).mul
    (continuous_mid J e)).mul (continuous_const (y := C.full φ e))).mul (continuous_end J d)
  apply a.congr
  intro x
  unfold ordered_pair middle_product
  have hx : J.read (euclidean_wave x) * J.cut e * C.full φ e =
      J.read (euclidean_wave x) * C.full φ e := by rw [mul_assoc,hl]
  rw [mul_assoc _ (J.read (euclidean_wave x) * J.cut e),hx]
  simp only [mul_assoc,← (J.cut_comm (external_bounded x d) d).eq]

def angular_pair (C : MultipletChart Z₀ F) (φ : V) (d t : ℝ) (w : Momentum) :=
  separated_pair C φ (pair_position t w) d

theorem angular_measurable (s : PointScalar F φ) (d t : ℝ) :
    AEStronglyMeasurable (angular_pair C φ d t) direction_law := by
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℝ)
    (f := fun e w => ordered_pair C φ (pair_position t w) d e)
  · intro e
    exact ((ordered_continuous C φ d e).stronglyMeasurable.comp_measurable
      (position_measurable t)).aestronglyMeasurable
  filter_upwards [time_separation t] with w hw
  exact ordered_limit C s _ hw d

#print axioms XuGap.EnergyUnits.position_measurable
#print axioms XuGap.EnergyUnits.position_time
#print axioms XuGap.EnergyUnits.time_separation
#print axioms XuGap.EnergyUnits.ordered_continuous
#print axioms XuGap.EnergyUnits.angular_measurable
end EnergyUnits
end XuGap
