import ChargeLimit.GLJointError

/-! The full Brillouin cube, its inscribed ball and its radial extent. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

def zone := {x : Space | ∀ a, |x a| ≤ Real.pi}

lemma zone_closed : IsClosed zone := by
  simp only [zone,Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma zone_meas : MeasurableSet zone := zone_closed.measurableSet

lemma zone_radius (hx : x ∈ zone) : ‖x‖ ≤ 2*Real.pi := by
  have h : ‖x‖^2 ≤ ∑ _ : Fin 4, Real.pi^2 := by
    rw [← Annulus.squares]
    exact Finset.sum_le_sum fun a _ => sq_le_sq.mpr (by rw [abs_of_pos Real.pi_pos]; exact hx a)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  exact le_of_sq_le_sq (by nlinarith) (by positivity)

lemma zone_compact : IsCompact zone :=
  (isCompact_closedBall (0:Space) (2*Real.pi)).of_isClosed_subset zone_closed
    fun _ hx => mem_closedBall_zero_iff.mpr (zone_radius hx)

lemma zone_ball (hx : ‖x‖ ≤ 1) : x ∈ zone := by
  intro i
  have h : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  exact h.trans (hx.trans (by linarith [Real.pi_gt_three]))

lemma zone_safe (hx : x ∈ zone) (hn : ‖x‖ ≠ 0) :
    (‖x‖,0,unitDir x) ∈ chart := by
  refine ⟨⟨norm_nonneg _,zone_radius hx⟩,⟨le_rfl,zero_le_one⟩,(unit_norm hn).le,
    Or.inr (unit_norm hn),fun a => ?_⟩
  change |‖x‖ * (unitDir x) a| ≤ Real.pi
  rw [unitDir,PiLp.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hn]
  exact hx a

end ChargeLimit.VectorLoop
