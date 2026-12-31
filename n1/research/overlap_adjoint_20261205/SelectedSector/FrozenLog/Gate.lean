import FrozenLog.Sheet

/-! The auxiliary sheet test is smooth in ambient matrices and equals the actual normalized squared-chord profile on the group. It is exactly one throughout the small logarithm support. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}
variable (p : Profile)
open Matrix NormedSpace
variable (g : SU2)
variable {U V : SU2}

def gate (M : Mat2) := p.χ ((2 - 2*PatchGap.scalar M)/sheet^2)

theorem gate_smooth : ContDiff ℝ ∞ (gate p) :=
  p.smooth.comp ((contDiff_const.sub (contDiff_const.mul PatchGap.scalar.contDiff)).div_const _)

theorem gate_group (U : SU2) :
    gate p (fundamental U) = p.χ ((chord U)^2/sheet^2) := by
  have e : 2 - 2*PatchGap.scalar (fundamental U) = (chord U)^2 := by
    change 2 - 2*(traceReal (fundamental U)/2) = _
    rw [ActualNativeCurvatureChord851.chord_sq,ActualNativeCurvatureChord851.traceReal_eq]
    ring
  rw [gate,e]

theorem gate_one (h : chord U ≤ sheet) : gate p (fundamental U) = 1 := by
  rw [gate_group]
  exact p.active _ (by positivity) ((div_le_one (sq_pos_of_pos sheet_pos)).mpr
    (pow_le_pow_left₀ (chord_nn _) h 2))

theorem gate_zero (h : 2*sheet ≤ chord U) : gate p (fundamental U) = 0 := by
  rw [gate_group]
  have k := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) sheet_pos.le) h 2
  exact p.zero _ ((le_div_iff₀ (sq_pos_of_pos sheet_pos)).mpr (by nlinarith))

def frozen (c t : ℝ) (M : Mat2) := gate p M • radial p c t (logarithm M)

theorem smooth (c t : ℝ) : ContDiff ℝ ∞ (frozen p c t) :=
  by
    have f : ContDiff ℝ ∞ (fun M => t⁻¹ • logarithm M) :=
      ContDiff.const_smul t⁻¹ HeldChart.smooth_log
    have v : ContDiff ℝ ∞ (fun M => t • clip p c (t⁻¹ • logarithm M)) :=
      ContDiff.const_smul t ((smooth_clip p c).comp f)
    exact (gate_smooth p).smul v

theorem bound (hc : 0 < c) (ht : 0 < t) (M : Mat2) :
    ‖frozen p c t M‖ ≤ 2*c*t := by
  rw [frozen,gate,norm_smul,Real.norm_eq_abs,abs_of_nonneg (p.nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (p.one _)).trans ?_
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm t]
  exact mul_le_mul_of_nonneg_right (clip_bound p hc _) ht.le

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.gate
#print axioms XuGap.FrozenLog.gate_smooth
#print axioms XuGap.FrozenLog.gate_group
#print axioms XuGap.FrozenLog.gate_one
#print axioms XuGap.FrozenLog.gate_zero
#print axioms XuGap.FrozenLog.frozen
#print axioms XuGap.FrozenLog.smooth
#print axioms XuGap.FrozenLog.bound
