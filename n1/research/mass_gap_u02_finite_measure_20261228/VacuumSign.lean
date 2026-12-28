import XuGap.MassInvertible

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Nonnegative orientation at the massless endpoint
-/

open XuGap.ActualU1SourceWellDefinedU01
variable {n : ℕ} [NeZero n]

theorem mass_continuous (U : Config n) : Continuous (fun m => majoranaMatrix U m) := by
  unfold majoranaMatrix massive
  exact continuous_const.mul ((Complex.continuous_ofReal.smul continuous_const).add
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const))

theorem vacuum_continuous (U : Config n) : Continuous (vacuum U) := by
  apply orderedWord_continuous (slotCount n) 0
    (fun m => orderedMatrix (majoranaMatrix U m)) (fun _ j => Fin.elim0 j) _ continuous_const
  apply continuous_matrix
  intro i j
  exact (continuous_apply _).comp ((continuous_apply _).comp (mass_continuous U))

variable (β : ℝ) (U : Config n) (e : Even n) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem vacuum_positive (m : ℝ) (hm : 0 < m) : 0 < (vacuum U m).re := by
  let f := fun t => (vacuum U t).re
  have hf : Continuous f := Complex.continuous_re.comp (vacuum_continuous U)
  by_contra! h
  have hz : (0:ℝ) ∈ Set.uIcc (f m) (f 1) := by
    apply Set.mem_uIcc_of_le
    · exact h
    · simp [f,unit_mass_vacuum e]
  obtain ⟨t,ht,htz⟩ := intermediate_value_uIcc hf.continuousOn hz
  have hp : 0 < t := lt_of_lt_of_le (lt_min hm zero_lt_one) ht.1
  apply vacuum_nonzero β U t e ha hp
  rw [← Complex.conj_eq_iff_re.mp (vacuum_real β U t e ha)]
  change (f t:ℂ) = 0
  rw [htz,Complex.ofReal_zero]

theorem vacuum_nonnegative (m : ℝ) (hm : 0 ≤ m) : 0 ≤ (vacuum U m).re := by
  have h : m ∈ closure (Set.Ioi (0:ℝ)) := by rwa [closure_Ioi,Set.mem_Ici]
  exact ContinuousWithinAt.closure_le h continuousWithinAt_const
    (Complex.continuous_re.comp (vacuum_continuous U)).continuousWithinAt
    (fun t ht => (vacuum_positive β U e ha t ht).le)

#print axioms XuGap.OriginalMeasure.mass_continuous
#print axioms XuGap.OriginalMeasure.vacuum_continuous
#print axioms XuGap.OriginalMeasure.vacuum_positive
#print axioms XuGap.OriginalMeasure.vacuum_nonnegative

end XuGap.OriginalMeasure
