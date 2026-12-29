import GenericProbe
import IterRatio

/-!
# A frequent bound on one diagonal rules out the full low-energy band
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {S : JointSpectrum H} {v : H}

theorem JointSpectrum.single_bound (hv : v ∈ S.bottomProbes) {e : ℝ}
    (read : S.denseRead {v} e) :
    ‖S.buffer - S.cut 0‖ ≤ Real.exp (-e) := by
  have small : ‖S.buffer - S.cut 0‖ ≤ 1 := by
    simpa using S.buffer_of_flat_cut (e := 0) rfl
  by_contra! h
  have pos := (Real.exp_pos _).trans h
  have ha := Real.log_lt_log (Real.exp_pos _) h
  rw [Real.log_exp] at ha
  obtain ⟨q,hq,hqe⟩ := exists_rat_btwn (neg_lt.mp ha)
  have nh := Real.log_nonpos (norm_nonneg _) small
  have hq' : 0 ≤ (q : ℝ) := by linarith
  have eq := S.equal_on_readings hq' hqe read (Set.mem_singleton v)
  have low := S.buffer_of_flat_cut (Set.mem_iInter.mp hv q eq)
  have b := Real.log_le_log pos low
  rw [Real.log_exp] at b
  linarith

theorem JointSpectrum.bound_from_ratio (hv : v ∈ S.bottomProbes)
    {r : ℝ} (hr : 0 < r) (h : ∀ n, iterRatio (S.buffer - S.cut 0) v n ≤ r) :
    ‖S.buffer - S.cut 0‖ ≤ r := by
  suffices goal : S.denseRead {v} (-Real.log r) by
    simpa [Real.exp_log hr] using JointSpectrum.single_bound hv goal
  rintro w (rfl : w = v)
  refine ⟨‖w‖^2,(Eventually.of_forall fun n => ?_).frequently⟩
  rw [S.diagonal_square,neg_neg,Real.exp_log hr,pow_add r (n+1) (n+1),← sq,mul_comm (‖w‖^2),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (iterRatio_bound hr.le h (n+1)) 2

theorem JointSpectrum.single_rate (hv : v ∈ S.bottomProbes) {e : ℝ} :
    S.denseRead {v} e ↔ ‖S.buffer - S.cut 0‖ ≤ Real.exp (-e) := by
  refine ⟨JointSpectrum.single_bound hv,fun h => ?_⟩
  rintro w (rfl : w = v)
  refine ⟨‖w‖^2,(Eventually.of_forall fun n => ?_).frequently⟩
  rw [S.diagonal_square,pow_add (Real.exp (-e)) (n+1) (n+1),← sq,mul_comm (‖w‖^2),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (iterRatio_bound (Real.exp_pos _).le (fun j => (iterRatio_le _ _ j).trans h) (n+1)) 2

#print axioms XuGap.JointSpectrum.single_bound
#print axioms XuGap.JointSpectrum.bound_from_ratio
#print axioms XuGap.JointSpectrum.single_rate
end XuGap
