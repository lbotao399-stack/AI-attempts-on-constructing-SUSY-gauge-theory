import ActualOldRareBranchGaussianInjection432
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Finite actual distinct physical rare event measurable on
the SAME Used coordinates. No differentiating hard event,
no new Gaussian sample or replacement of the numerical
χrare variant. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I RR O E:Type}[Fintype I][DecidableEq I][Fintype RR]
  [Fintype O][Fintype E]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
local notation "Used"=>A.used
variable (R:ActualOldRareSelectedRead432 A (O:=O))
variable (S:ActualOldRareSelectedRead432 A (O:=E))
local notation "F"=>actualOldRareBranchEventUnion432 A R S

theorem actualOldRareActualNoiseRadiusMeasurable432(e:Link N.val):
    Measurable (fun z:Used→ℝ=>actualOldOccupiedUsedNoiseRadius432 A z e):=by
  unfold actualOldOccupiedUsedNoiseRadius432
  apply Real.continuous_sqrt.measurable.comp
  apply Finset.measurable_fun_sum
  intro i _
  by_cases h:(A.w.loc i.val).1=e
  · simpa [h] using (measurable_pi_apply i).pow 2
  · simp [h]

theorem actualOldRareBranchEventMeasurable432(threshold:ℝ):
    MeasurableSet {z:Used→ℝ|actualOldRareBranchEvent432 A R S threshold z}:=by
  have h:{z:Used→ℝ|actualOldRareBranchEvent432 A R S threshold z}=
      ⋂e:F,{z:Used→ℝ|threshold≤actualOldOccupiedUsedNoiseRadius432 A z e.val}:=by
    ext z
    simp [actualOldRareBranchEvent432]
  rw [h]
  exact MeasurableSet.iInter (fun e=>measurableSet_le measurable_const
    (actualOldRareActualNoiseRadiusMeasurable432 A e.val))

end Step17Source.Occupied.Marked
