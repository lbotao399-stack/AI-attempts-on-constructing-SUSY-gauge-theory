import FrozenLog.Separation

/-! Fix nested radii in the original Lie coordinates and fundamental chord. The outer sheet is valid beyond the entire support of the scalar gate. -/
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

theorem sheet_exists :
    ∃ d : ℝ, 0 < d ∧ ∀ U, chord U ≤ 2*d →
      link (logarithm (fundamental U)) = U ∧ square (logarithm (fundamental U)) ≤ radius^2 := by
  have f : Continuous (fun U : SU2 => square (logarithm (fundamental U))) :=
    smooth_square.continuous.comp (HeldChart.smooth_log.continuous.comp HeldChart.continuous_input)
  have u : square (logarithm (fundamental 1)) < radius^2 := by
    rw [fund_one,HeldChart.log_one,square_zero]
    exact sq_pos_of_pos radius_pos
  have w : ∀ᶠ U : SU2 in 𝓝 1, square (logarithm (fundamental U)) ≤ radius^2 :=
    (f.tendsto 1).eventually (ge_mem_nhds u)
  obtain ⟨d,hd,e⟩ := isolate (HeldChart.link_log.and w)
  exact ⟨d/2,half_pos hd,fun U h => e U (by linarith)⟩

def sheet := sheet_exists.choose
theorem sheet_pos : 0 < sheet := sheet_exists.choose_spec.1

theorem on_sheet (h : chord U ≤ 2*sheet) :
    link (logarithm (fundamental U)) = U ∧ square (logarithm (fundamental U)) ≤ radius^2 :=
  sheet_exists.choose_spec.2 U h

theorem inner_exists :
    ∃ d : ℝ, 0 < d ∧ d ≤ radius ∧ ∀ a, square a ≤ d^2 → chord (link a) ≤ sheet := by
  have h : ∀ᶠ a in 𝓝 0, chord (link a) ≤ sheet :=
    (chord_cont.comp HeldChart.continuous_link).continuousAt.eventually
      (ge_mem_nhds (by rw [Function.comp_apply,HeldChart.link_zero,AxialCopies.unit_chord]
                       exact sheet_pos))
  obtain ⟨r,hr,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨min radius r,lt_min radius_pos hr,min_le_left _ _,fun a ha => b ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (of_square (le_min radius_pos.le hr.le) ha).trans (min_le_right _ _)

def inner := inner_exists.choose
theorem inner_pos : 0 < inner := inner_exists.choose_spec.1
theorem inner_le : inner ≤ radius := inner_exists.choose_spec.2.1
theorem inner_chord (h : square a ≤ inner^2) : chord (link a) ≤ sheet :=
  inner_exists.choose_spec.2.2 a h

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.sheet_exists
#print axioms XuGap.FrozenLog.sheet
#print axioms XuGap.FrozenLog.sheet_pos
#print axioms XuGap.FrozenLog.on_sheet
#print axioms XuGap.FrozenLog.inner_exists
#print axioms XuGap.FrozenLog.inner
#print axioms XuGap.FrozenLog.inner_pos
#print axioms XuGap.FrozenLog.inner_le
#print axioms XuGap.FrozenLog.inner_chord
