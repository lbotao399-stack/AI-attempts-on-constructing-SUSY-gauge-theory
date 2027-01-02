import FrozenLog.Gate

/-! On the protected sheet the matrix extension is identically the radial prescription. A delayed scale puts every possible nonzero value where the additional gate is one. -/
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

variable (hc : 0 < c) (ht : 0 < t) (small : 2*(c*t) ≤ inner)

include hc ht small in
theorem radial_eq (h : chord U ≤ 2*sheet) :
    frozen p c t (fundamental U) = radial p c t (logarithm (fundamental U)) := by
  rw [frozen]
  by_cases q : (2*(c*t))^2 ≤ square (logarithm (fundamental U))
  · rw [radial_outside p ht hc q,smul_zero]
  have v := inner_chord ((le_of_not_ge q).trans (pow_le_pow_left₀ (by positivity) small 2))
  rw [(on_sheet h).1] at v
  rw [gate_one p v,one_smul]

include hc ht small in
theorem freeze (h : chord U ≤ 2*sheet) :
    frozen p c t (fundamental U) =
      p.χ (square (logarithm (fundamental U))/(c*t)^2) • logarithm (fundamental U) := by
  rw [radial_eq p hc ht small h,formula p ht]

include hc ht small in
theorem exact_link (h : square a ≤ (c*t)^2) :
    frozen p c t (fundamental (link a)) = a := by
  have w : square a ≤ inner^2 :=
    h.trans (pow_le_pow_left₀ (by positivity) (by linarith [mul_pos hc ht]) 2)
  rw [frozen,gate_one p (inner_chord w),one_smul,decode
    (w.trans (pow_le_pow_left₀ inner_pos.le inner_le 2)),radial_inside p ht hc h]

theorem outside (h : 2*sheet ≤ chord U) : frozen p c t (fundamental U) = 0 := by
  rw [frozen,gate_zero p h,zero_smul]

include hc ht small in
theorem away (h : sheet < chord U) : frozen p c t (fundamental U) = 0 := by
  rcases le_total (2*sheet) (chord U) with v|v
  · exact outside p v
  rw [radial_eq p hc ht small v]
  refine radial_outside p ht hc (le_of_not_gt fun y => ?_)
  have d := inner_chord (y.le.trans (pow_le_pow_left₀ (by positivity) small 2))
  rw [(on_sheet v).1] at d
  exact h.not_ge d

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.radial_eq
#print axioms XuGap.FrozenLog.freeze
#print axioms XuGap.FrozenLog.exact_link
#print axioms XuGap.FrozenLog.outside
#print axioms XuGap.FrozenLog.away
