import FrozenLog.Pair

/-! The closure of the nonzero set stays inside the injective identity sheet, uniformly for arbitrary frozen and copied link values. -/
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

def region (c t : ℝ) := {U : SU2 | chord U ≤ sheet ∧
  square (logarithm (fundamental U)) ≤ (2*(c*t))^2}

theorem closed (c t : ℝ) : IsClosed (region c t) :=
  (isClosed_le chord_cont continuous_const).inter (isClosed_le
    (smooth_square.continuous.comp (HeldChart.smooth_log.continuous.comp HeldChart.continuous_input))
    continuous_const)

include hc ht small in
theorem support :
    tsupport (fun U : SU2 => frozen p c t (fundamental U)) ⊆ region c t := by
  apply closure_minimal _ (closed c t)
  intro U hu
  change frozen p c t (fundamental U) ≠ 0 at hu
  have h : chord U ≤ sheet := le_of_not_gt fun y => hu (away p hc ht small y)
  refine ⟨h,le_of_not_gt fun v => hu ?_⟩
  rw [frozen,radial_outside p ht hc v.le,smul_zero]

theorem compact (c t : ℝ) :
    IsCompact (tsupport (fun U : SU2 => frozen p c t (fundamental U))) :=
  (isClosed_tsupport _).isCompact

include hc ht small in
theorem chart {U : SU2} (h : U ∈ tsupport (fun V : SU2 => frozen p c t (fundamental V))) :
    link (logarithm (fundamental U)) = U ∧
    square (logarithm (fundamental U)) ≤ (2*(c*t))^2 := by
  have k := support p hc ht small h
  exact ⟨(on_sheet (k.1.trans (by linarith [sheet_pos]))).1,k.2⟩

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.region
#print axioms XuGap.FrozenLog.closed
#print axioms XuGap.FrozenLog.support
#print axioms XuGap.FrozenLog.compact
#print axioms XuGap.FrozenLog.chart
