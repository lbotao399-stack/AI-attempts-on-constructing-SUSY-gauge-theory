import MatchedQuotient

/-!
# The exact one-sided norm of an arbitrary signed link-density error
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped BigOperators
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
variable {n m : ℕ}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

variable {t : PrimaryHistory}


theorem PatchTest.excess_le (p : PatchTest n) {f : Config n → ℝ}
    (h : Integrable f (linkMeasure n)) :
    p.read f ≤ ∫ U, max (f U) 0 ∂linkMeasure n := by
  apply integral_mono (p.integrable h) h.pos_part
  intro U
  rcases le_total 0 (f U) with e|e
  · exact (mul_le_of_le_one_left e (p.bound U).2).trans (le_max_left _ _)
  exact (mul_nonpos_of_nonneg_of_nonpos (p.bound U).1 e).trans (le_max_right _ _)

theorem PatchTest.excess_sharp {f : Config n → ℝ} (m : Measurable f)
    (h : Integrable f (linkMeasure n)) :
    IsGreatest (Set.range (fun p : PatchTest n => p.read f))
      (∫ U, max (f U) 0 ∂linkMeasure n) := by
  refine ⟨?_,?_⟩
  · refine ⟨onSet {U | 0 < f U} (measurableSet_lt measurable_const m),?_⟩
    apply integral_congr_ae
    refine Eventually.of_forall fun U => ?_
    by_cases e : 0 < f U
    · simp [onSet,Set.indicator,e,max_eq_left e.le]
    simp [onSet,Set.indicator,e,max_eq_right (le_of_not_gt e)]
  rintro _ ⟨p,rfl⟩
  exact p.excess_le h

theorem excess_mass {f : Config n → ℝ} (h : Integrable f (linkMeasure n)) :
    (∫ U, max (f U) 0 ∂linkMeasure n) =
      ((∫ U, |f U| ∂linkMeasure n) + ∫ U, f U ∂linkMeasure n) / 2 := by
  rw [← integral_add h.abs h, ← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  dsimp only
  rcases le_total 0 (f U) with e|e
  · rw [max_eq_left e,abs_of_nonneg e]
    ring
  rw [max_eq_right e,abs_of_nonpos e]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.PatchTest.excess_le
#print axioms XuGap.MagneticGrid.PatchTest.excess_sharp
#print axioms XuGap.MagneticGrid.excess_mass
