import XuGap.ActualU2SectorProjection
namespace XuGap.ActualU2SectorRegions
noncomputable section
open scoped Matrix BigOperators Matrix.L2OpNorm
open ActualFiniteSU2OverlapU01 ActualU2SectorProjection ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01 ActualU1GaugeContinuityU01
variable {n:ℕ} [NeZero n]
def sectorRead (U:Config n) : ℝ := ((-(1/2:ℂ))*Matrix.trace (polarityExtension (wilsonH U))).re
theorem sectorRead_continuous : Continuous (sectorRead (n:=n)) := by
  unfold sectorRead Matrix.trace
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).comp ((continuous_apply i).comp (polarityExtension_continuous.comp wilsonH_continuous))
theorem sectorRead_literal (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    sectorRead U=(nativeSector U:ℝ) := by
  rw [sectorRead,polarityExtension_eq_actual β U (actual_slack_admitted β U h),polarity_trace_rank β U h]
  unfold nativeSector
  push_cast
  have hn : ((n:ℂ)^4).re=(n:ℝ)^4 := by rw [←Nat.cast_pow,Complex.natCast_re,Nat.cast_pow]
  simp [Complex.mul_re,Complex.sub_re,Complex.natCast_re]
  rw [hn]
  ring
def sectorRegion (β:ℝ) (z:ℤ) : Set (Config n) := {U|gaugeDensity β U≠0 ∧ nativeSector U=z}
theorem sectorRegion_open (β:ℝ) (z:ℤ) : IsOpen (sectorRegion (n:=n) β z) := by
  have he : sectorRegion (n:=n) β z = {U|gaugeDensity β U≠0} ∩ {U| |sectorRead U-(z:ℝ)|<1/2} := by
    ext U
    simp only [sectorRegion,Set.mem_setOf_eq,Set.mem_inter_iff]
    by_cases h:gaugeDensity β U≠0
    · simp only [sectorRead_literal β U h]
      simp [h]
      constructor
      · intro he; rw [he,sub_self,abs_zero]; norm_num
      · intro hs
        rw [abs_lt] at hs
        have h1 : nativeSector U-z≤0 := by
          by_contra hn
          have : 1≤nativeSector U-z := by omega
          have ht : 1≤(nativeSector U:ℝ)-(z:ℝ) := by exact_mod_cast this
          linarith [hs.2]
        have h2 : 0≤nativeSector U-z := by
          by_contra hn
          have : nativeSector U-z≤-1 := by omega
          have ht : (nativeSector U:ℝ)-(z:ℝ)≤-1 := by exact_mod_cast this
          linarith [hs.1]
        omega
    · simp [h]
  rw [he]
  exact (isOpen_ne.preimage (gaugeDensity_continuous β)).inter
    (isOpen_lt ((sectorRead_continuous.sub continuous_const).abs) continuous_const)
#print axioms sectorRead_continuous
#print axioms sectorRead_literal
#print axioms sectorRegion_open
end
end XuGap.ActualU2SectorRegions
