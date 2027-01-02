import Su2Network.Exponential

/-! All positive-link perturbations have one common bound, independent of the box and the center. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {d : Window}

theorem rate_pos (s : ℝ) : 0 < chargeRate s := by unfold chargeRate; positivity

omit [NeZero n] in
theorem rotation_bound (u : Chart n) (e : Link n) (hu : Inside d.radius u) :
    ‖rotations u e‖ ≤ 3 * d.radius := by
  apply (norm_sum_le _ _).trans
  have hh (k : Fin 3) : ‖u (e,k) • generator k‖ ≤ d.radius := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (generator_norm k)).trans (hu _)
  simpa using Finset.sum_le_sum (s:=Finset.univ) fun k _ => hh k

omit [NeZero n] in
theorem move_close (U : Config n) (u : Chart n) (hu : Inside d.radius u)
    (hd : 3*d.radius ≤ 1/2) : ‖move U u - actual U‖ ≤ 6*d.radius := by
  have hr := d.radius_pos
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro e
  change ‖actual U e * NormedSpace.exp ℂ (rotations u e) - actual U e‖ ≤ _
  rw [← mul_sub_one]
  apply (norm_mul_le _ _).trans
  rw [link_norm,one_mul]
  linarith [exp_small _ (rotation_bound u e hu) hd]

theorem exp_rows (e : Link n) (hs : chargeRate d.rate * d.radius ≤ 1/2) :
    Rows d (color e.1) (color e.1)
      (fun u => NormedSpace.exp ℂ (rotations u e) - 1) (2*(chargeRate d.rate * d.radius)) := by
  let b := chargeRate d.rate * d.radius
  have hb : 0 ≤ b := mul_nonneg (rate_pos _).le d.radius_pos.le
  refine charged_sum (fun k => (↑(k+1).factorial:ℂ)⁻¹) (fun k => coefficient_le _)
    (A:=fun k u => (rotations u e)^(k+1)) (fun k => ?_) (small_sum b)
    (fun u _ => exp_tail _)
  apply ((rotation_rows d e).pow (k+1)).mono
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hs k) hb

def linkCost (s : ℝ) := 6 * chargeRate s

theorem linkCost_pos (s : ℝ) : 0 < linkCost s := mul_pos (by norm_num) (rate_pos _)

theorem link_rows (U : Config n) (e : Link n) (hs : chargeRate d.rate * d.radius ≤ 1/2) :
    Rows d (color e.1) (color e.1)
      (fun u => move U u e - actual U e) (linkCost d.rate * d.radius) := by
  have hh := (from_color d e.1 _ (link_norm U e).le).mul (exp_rows e hs)
  refine (hh.congr ?_).mono (by unfold linkCost; exact le_of_eq (by ring))
  intro u _
  rw [mul_sub,mul_one]
  rfl

end XuGap.Su2Construction.Network
end
