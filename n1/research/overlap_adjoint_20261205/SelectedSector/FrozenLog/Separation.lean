import FrozenLog.Group

/-! A sufficiently small physical chord selects the correct logarithm sheet. Compactness removes any reliance on a second inverse near the negative identity. -/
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

theorem chord_nn (U : SU2) : 0 ≤ chord U := Real.sqrt_nonneg _

theorem chord_cont : Continuous (chord : SU2 → ℝ) := by
  have e : chord = fun U : SU2 => AxialCopies.norm₂ (fundamental U-1) := by
    funext U
    rw [← AxialCopies.distance_one,AxialCopies.distance,fund_one]
    rfl
  rw [e]
  exact AxialCopies.norm₂_cont.comp (HeldChart.continuous_input.sub continuous_const)

open scoped Matrix.Norms.L2Operator in
theorem chord_pos (h : U ≠ 1) : 0 < chord U := by
  have e : fundamental U ≠ fundamental 1 := fun w => h (ActualSU2HaarU01.mat_injective w)
  rw [← AxialCopies.distance_one,AxialCopies.distance]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr e)

theorem isolate {P : SU2 → Prop} (h : ∀ᶠ U in 𝓝 1, P U) :
    ∃ d : ℝ, 0 < d ∧ ∀ U, chord U ≤ d → P U := by
  obtain ⟨s,v,m,j⟩ := mem_nhds_iff.mp h
  by_cases k : sᶜ.Nonempty
  · obtain ⟨u,w,a⟩ := m.isClosed_compl.isCompact.exists_isMinOn k chord_cont.continuousOn
    have e : u ≠ 1 := fun z => w (z.symm ▸ j)
    refine ⟨chord u/2,half_pos (chord_pos e),fun U hU => v (by_contra ?_)⟩
    intro q
    exact (not_lt_of_ge (a q)) (hU.trans_lt (half_lt_self (chord_pos e)))
  exact ⟨1,one_pos,fun U _ => v (by_contra fun w => k ⟨U,w⟩)⟩

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.chord_nn
#print axioms XuGap.FrozenLog.chord_cont
#print axioms XuGap.FrozenLog.chord_pos
#print axioms XuGap.FrozenLog.isolate
