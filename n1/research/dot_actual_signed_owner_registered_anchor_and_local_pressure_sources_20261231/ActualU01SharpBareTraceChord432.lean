import ActualU01SharpBareBetaReweight432
import ActualOldE2ForceOriginalChordGuard432

/-! Literal original bare β trace derivative is six physical
positive faces per site minus half their actual chord² sum.
All sorted labels and true native plaquette kept; no arbitrary
observable or volume-independent normalized estimate here. -/
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
  ActualNativeCollarCompensatedStartup ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

def actualU01BarePositiveChordSum432(U:Config n):ℝ:=
  ∑x:Site n,∑μ:Fin 4,∑ν:Fin 4,
    if μ<ν then ‖plaquette U x μ ν-1‖^2 else 0

theorem actualU01BareTraceChord432(U:Config n):
    actualU01BareTraceAction432 U=
      6*(Fintype.card (Site n):ℝ)-actualU01BarePositiveChordSum432 U/2:=by
  have hslot(x:Site n)(μ ν:Fin 4):
    (if μ<ν then traceReal (plaquette U x μ ν)/2 else 0)=
      (if μ<ν then (1:ℝ) else 0)-
        (if μ<ν then ‖plaquette U x μ ν-1‖^2 else 0)/2:=by
    by_cases h:μ<ν
    · have he:=actualOldFundChordSquared432 (actualOldPlaquetteGroup432 U (x,μ,ν))
      rw [actualOldPlaquetteGroupRead432] at he
      unfold actualChordSquared at he
      simp [h]
      linarith
    · simp [h]
  have hcard:(∑μ:Fin 4,∑ν:Fin 4,if μ<ν then (1:ℝ) else 0)=6:=by
    norm_num [Fin.sum_univ_four]
  unfold actualU01BareTraceAction432 actualU01BarePositiveChordSum432
  simp_rw [hslot,Finset.sum_sub_distrib,←Finset.sum_div,hcard]
  simp [mul_comm]

theorem actualU01BareTraceActionContinuous432:
    Continuous (actualU01BareTraceAction432 (n:=n)):=by
  unfold actualU01BareTraceAction432
  apply continuous_finset_sum
  intro x _
  apply continuous_finset_sum
  intro μ _
  apply continuous_finset_sum
  intro ν _
  by_cases h:μ<ν
  · simp only [h,if_true]
    exact (ActualU1GaugeContinuityU01.traceReal_continuous.comp
      (ActualU1GaugeContinuityU01.plaquette_continuous x μ ν)).div_const _
  · simp [h]

/-- Compact physical full link group, not the admitted subset:
the finite bare trace action has a uniform-in-U finite cap.
The cap may grow with the number of physical sites. -/
theorem actualU01BareTraceActionBounded432:
    ∃C:ℝ,0≤C ∧ ∀U:Config n,‖actualU01BareTraceAction432 U‖≤C:=by
  have h:=((actualU01BareTraceActionContinuous432 (n:=n)).norm.isCompact_range).bddAbove
  obtain ⟨C,hC⟩:=h
  exact ⟨max 0 C,le_max_left _ _,fun U=>
    (hC (Set.mem_range_self U)).trans (le_max_right _ _)⟩

end
end XuGap
