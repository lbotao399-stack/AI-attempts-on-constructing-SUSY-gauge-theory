import ChargeLimit.AnnSize
import ChargeLimit.AnnPower

/-! Integrating a radial error over the disjoint cells dominates the sampled errors. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}
open Propagator (label momentum)
variable {N : ℕ+} {k l : Lattice N}

lemma bound (h : x ∈ cell k) : ‖x‖ ≤ 2 * ‖index k‖ := by
  have he := norm_le_norm_sub_add x (index k)
  linarith [(range k).1,near h]

lemma in_ball (k : Lattice N) : cell k ⊆ closedBall 0 (2*(N.val:ℝ)) := by
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (bound hx).trans (by gcongr; exact (range k).2)

lemma boxes_sub (N : ℕ+) : boxes N ⊆ closedBall 0 (2*(N.val:ℝ)) :=
  iUnion_subset in_ball

lemma bound_power (m : ℕ) (h : x ∈ cell k) :
    1 / ‖index k‖^m ≤ 2^m * power m x := by
  have hp := (range k).1
  have he : max 1 ‖x‖ ≤ 2 * ‖index k‖ := max_le (by linarith) (bound h)
  unfold power
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he _

lemma cell_sum (N : ℕ+) (m : ℕ) :
    ∑ k : Lattice N, 1/‖index k‖^m ≤
      2^m * ∫ x in closedBall 0 (2*(N.val:ℝ)), power m x := by
  have hi := power_int m (2*(N.val:ℝ))
  have hm := setIntegral_mono_set hi
    (Eventually.of_forall fun x => (power_pos m x).le) (show boxes N ≤ᵐ[volume] closedBall (0:Space) (2*(N.val:ℝ)) from
      Eventually.of_forall fun _ h => boxes_sub N h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [boxes,integral_iUnion_fintype cell_meas (disjoint N)
    (fun k => hi.mono_set (in_ball k)),Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← integral_const_mul]
  have hf : volume (cell k) < ⊤ := by rw [unit_volume]; simp
  have hc : IntegrableOn (fun _ => 1/‖index k‖^m) (cell k) := integrableOn_const hf.ne
  have h := setIntegral_mono_on hc ((hi.mono_set (in_ball k)).const_mul (2^m))
    (cell_meas _) (fun _ hx => bound_power m hx)
  simpa only [setIntegral_const,Measure.real,unit_volume,ENNReal.toReal_one,one_smul] using h

end ChargeLimit.Annulus
