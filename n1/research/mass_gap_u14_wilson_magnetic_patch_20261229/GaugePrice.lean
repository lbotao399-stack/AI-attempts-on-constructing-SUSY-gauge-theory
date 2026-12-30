import WilsonPatch.GaugeSlope

/-!
# Two-sided estimates relative to the density at the identity
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)

theorem exp_floor {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : Real.exp (-x) ≤ 1-x/2 := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x)
    (by linarith : 0 ≤ 1-x/2)
  nlinarith [mul_nonneg a (sub_nonneg.mpr b)]

structure CollarConstant where
  κ : ℝ
  pos : 0 < κ
  bound : ∀ u : SU2, collar (fundamental u) ≤ collar 1 ∧
    collar 1 * (1 - κ * ‖(1:Mat2)-fundamental u‖^2 / 2) ≤ collar (fundamental u)

theorem constant_exists : Nonempty CollarConstant := by
  obtain ⟨K,p,g⟩ := collar_difference
  have c := collar_identity_positive
  refine ⟨⟨K^2 / collar 1,by positivity,?_⟩⟩
  intro u
  obtain ⟨a,b⟩ := g u
  have r : collar 1 * (K^2 / collar 1) = K^2 := by field_simp
  have s := congrArg (fun z : ℝ => z * ‖(1:Mat2)-fundamental u‖^2) r
  dsimp only at s
  exact ⟨by linarith only [a],by linarith only [b,s]⟩

variable (c : CollarConstant) {β δ : ℝ}

def level (β : ℝ) := Real.exp β * collar 1

theorem level_pos (β : ℝ) : 0 < level β := mul_pos (Real.exp_pos _) collar_identity_positive

def rate (c : CollarConstant) (β δ : ℝ) :=
  level β * Real.exp (-((c.κ+β/2)*δ^2))

theorem rate_pos (c : CollarConstant) (β δ : ℝ) : 0 < rate c β δ :=
  mul_pos (level_pos _) (Real.exp_pos _)

include c in
theorem upper_plane (hβ : 0 ≤ β) (u : SU2) : plaquetteWeight β (fundamental u) ≤ level β := by
  refine (mul_le_mul_of_nonneg_left (c.bound u).1 (Real.exp_pos _).le).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) collar_identity_positive.le
  linarith only [mul_nonneg hβ (sub_nonneg.mpr (ActualU1GaugeAdmissionU01.fundamental_trace_le u))]

theorem lower_plane (hβ : 0 ≤ β) (a : c.κ * δ^2 ≤ 1) (u : SU2)
    (h : ‖(1:Mat2)-fundamental u‖ ≤ δ) :
    rate c β δ ≤ plaquetteWeight β (fundamental u) := by
  have d := pow_le_pow_left₀ (norm_nonneg _) h 2
  have b : Real.exp (β - β/2*δ^2) ≤ Real.exp (β/2*traceReal (fundamental u)) := by
    rw [Real.exp_le_exp]
    rw [fundamental_chord_sq] at d
    linarith only [mul_le_mul_of_nonneg_left d hβ]
  have g : collar 1 * Real.exp (-(c.κ * δ^2)) ≤ collar (fundamental u) := by
    refine le_trans ?_ (c.bound u).2
    apply mul_le_mul_of_nonneg_left _ collar_identity_positive.le
    exact (exp_floor (mul_nonneg c.pos.le (sq_nonneg _)) a).trans (by
      linarith only [mul_le_mul_of_nonneg_left d c.pos.le])
  refine le_trans ?_ (mul_le_mul b g (mul_pos collar_identity_positive (Real.exp_pos _)).le
    (Real.exp_pos _).le)
  rw [rate,level,show -((c.κ+β/2)*δ^2) = -(β/2*δ^2) + -(c.κ*δ^2) by ring,
    Real.exp_add,sub_eq_add_neg,Real.exp_add]
  exact le_of_eq (by ring)

#print axioms XuGap.MagneticGrid.WilsonPatch.exp_floor
#print axioms XuGap.MagneticGrid.WilsonPatch.CollarConstant
#print axioms XuGap.MagneticGrid.WilsonPatch.constant_exists
#print axioms XuGap.MagneticGrid.WilsonPatch.level
#print axioms XuGap.MagneticGrid.WilsonPatch.level_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.rate
#print axioms XuGap.MagneticGrid.WilsonPatch.rate_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.upper_plane
#print axioms XuGap.MagneticGrid.WilsonPatch.lower_plane

end XuGap.MagneticGrid.WilsonPatch
