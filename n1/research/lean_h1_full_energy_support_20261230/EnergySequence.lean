import EnergyBand
import EnergyResidual
import EnergyExact
import TheorySequence

/-!
# Disjoint positive energy bands yield smooth Weyl sequences along the full ray
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

open GoT.Ward GoT.Physical
variable {T : Theory}

theorem sequence (h : SYM T) {u : ℝ} (eu : threshold T ≤ u) : AtEnergy T u := by
  obtain ⟨M⟩ := model_exists h
  have hu : 0 < u := (calibrated h).1.trans_le eu
  let d (n : ℕ) : ℝ := u + 1 / ((n : ℝ) + 1)
  have above (n) : u < d n := lt_add_of_pos_right _ (by positivity)
  have strict : StrictAnti d := strictAnti_nat_of_succ_lt fun n => by
    unfold d
    rw [Nat.cast_succ]
    have m : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have s : (n : ℝ) + 1 < (n : ℝ) + 1 + 1 := by linarith
    linarith [one_div_lt_one_div_of_lt m s]
  have lim : Tendsto d atTop (𝓝 u) := by
    simpa [d] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add u
  choose v bands using fun n => band h M (eu.trans (above (n+1)).le) (strict (Nat.lt_succ_self n))
  have unit (n) : ‖(v n : T.H)‖ = 1 := (bands n).1
  have low (n) : M.J.cut u (v n) = 0 := by
    have z := DFunLike.congr_fun (M.J.nested (above (n+1)).le) (v n : T.H)
    rw [ContinuousLinearMap.mul_apply, (bands n).2.1, map_zero] at z
    exact z.symm
  have disj (i j : ℕ) (lt : i < j) : ⟪(v i : T.H), (v j : T.H)⟫_ℂ = 0 :=
    shell_ortho M.toBase (strict.antitone (show i+1 ≤ j from lt)) (bands i).2.1 (bands j).2.2
  refine ⟨v, ⟨unit, ?_⟩, fun n => away M hu.le (low n), ?_⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with ij | ji
    · exact disj i j ij
    change ⟪(v i : T.H), (v j : T.H)⟫_ℂ = 0
    rw [← inner_conj_symm, disj j i ji, map_zero]
  have top := (lim.pow 2).sub_const (u ^ 2)
  rw [sub_self] at top
  have small := squeeze_zero (fun n => sq_nonneg _)
    (fun n => residual_at h M hu (above n) (v n) (low n) (unit n) (bands n).2.2) top
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using small.sqrt

#print axioms GoT.Energy.sequence
end GoT.Energy
