import FdCut
import FdTail

/-!
# Support-preserving compact approximation in the full Schwartz topology
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem compact : CutClaim := by
  intro f
  obtain ⟨u,a⟩ := cutoffs
  refine ⟨fun n => truncate (u n) f,?_,fun n => ?_⟩
  · apply tendsto_sub_nhds_zero_iff.mp
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).mp
      (schwartz_withSeminorms ℂ E4 ℂ),tendsto_iInf]
    rintro ⟨k,j⟩
    rw [tendsto_comap_iff]
    obtain ⟨C,_,h⟩ := tail_bound a f k j
    have y := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    simp only [← mul_div_assoc,mul_one,mul_zero] at y
    exact squeeze_zero (fun n => apply_nonneg (SchwartzMap.seminorm ℂ k j : Seminorm ℂ Test) (truncate (u n) f - f)) h y
  · exact ⟨(a.1 n).mul_right (f' := (f : E4 → ℂ)),
      tsupport_mul_subset_right (f := (u n : E4 → ℂ)) (g := (f : E4 → ℂ))⟩

#print axioms FieldReconstruction.compact
end FieldReconstruction
