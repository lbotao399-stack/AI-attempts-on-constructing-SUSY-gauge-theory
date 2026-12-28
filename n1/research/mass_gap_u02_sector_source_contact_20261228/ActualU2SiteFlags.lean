import XuGap.ActualU2Flags
namespace XuGap.ActualU2SiteFlags
noncomputable section
open scoped Matrix BigOperators
open MeasureTheory ActualFiniteSU2OverlapU01 ActualU2Flags ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
variable {n:ℕ} [NeZero n]
def faceSites (p:Face n) : Finset (Site n) :=
  {p.1,advance p.1 p.2.val.1, advance p.1 p.2.val.2, advance (advance p.1 p.2.val.1) p.2.val.2}
def siteFlags (t:ℝ) (U:Config n) : Finset (Site n) := (faceFlags t U).biUnion faceSites
def siteFlagRegion (t:ℝ) (D:Finset (Site n)) : Set (Config n) := {U|siteFlags t U=D}
theorem siteFlags_measurable (t:ℝ) (D:Finset (Site n)) : MeasurableSet (siteFlagRegion t D) := by
  have h : siteFlagRegion t D = ⋃ F:Finset (Face n), if F.biUnion faceSites=D then flagRegion t F else ∅ := by
    ext U
    simp only [siteFlagRegion,siteFlags,Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨faceFlags t U,by simp [h,flagRegion]⟩
    · rintro ⟨F,h⟩
      split_ifs at h with hF
      · have hEq : faceFlags t U=F := h
        simpa [hEq] using hF
      · exact False.elim h
  rw [h]
  apply MeasurableSet.iUnion
  intro F
  split_ifs
  · exact flagRegion_measurable t F
  · exact MeasurableSet.empty
theorem siteFlags_partition (t:ℝ) (g:Config n→ℂ) (U:Config n) :
    (∑ D:Finset (Site n),(siteFlagRegion t D).indicator g U)=g U := by
  rw [Finset.sum_eq_single (siteFlags t U)]
  · simp [siteFlagRegion,Set.indicator_of_mem]
  · intro D _ h
    apply Set.indicator_of_not_mem
    simpa [siteFlagRegion] using Ne.symm h
  · simp
theorem original_word_site_flag_partition (β m t:ℝ) (k:ℕ)
    (f:Config n→Fin k→Slot n→ℂ) (hf:Continuous f) :
    (∑ D:Finset (Site n), ∫ U in siteFlagRegion t D, (gaugeDensity β U:ℂ)*fieldWord U m k (f U) ∂linkMeasure n)=
    ∫ U, (gaugeDensity β U:ℂ)*fieldWord U m k (f U) ∂linkMeasure n := by
  have hg:=actual_weighted_word_integrable β m k f hf (actual_slack_admitted β)
  let g:=fun U:Config n=>(gaugeDensity β U:ℂ)*fieldWord U m k (f U)
  simp_rw [←integral_indicator (siteFlags_measurable t _)]
  rw [←integral_finset_sum]
  · exact integral_congr_ae (Filter.Eventually.of_forall (siteFlags_partition t g))
  · intro D _
    exact hg.indicator (siteFlags_measurable t D)
#print axioms siteFlags_measurable
#print axioms siteFlags_partition
#print axioms original_word_site_flag_partition
end
end XuGap.ActualU2SiteFlags
