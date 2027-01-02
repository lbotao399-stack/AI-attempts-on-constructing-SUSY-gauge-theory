import ExactContacts.GaugePair
import ExactContacts.OriginalReading
import ExactContacts.TraceOutside

/-!
# The original numerator, denominator, and spectral statistic under arbitrary site rotations
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable (b : Geometry) (g : Site b.n → SU2) (A : Config b.n) (β r : ℝ)

theorem vacuum_spectral :
    twistedGauge β A * emptyRead A = twistedGauge β A * magnitude (Magnetic.overlap A) := by
  by_cases h : Magnetic.gaugeDensity β A = 0
  · simp only [gauge_eq,h,zero_mul]
  apply Complex.ofReal_injective
  rw [← vacuum_density b.even,LatticeDag.Exchange.magnetic_eq,majorana_zero,read_all,
    map_one,empty_value b h,Complex.ofReal_mul,gauge_eq]

theorem vacuum_invariant : twistedGauge β (gaugeMove g A) * emptyRead (gaugeMove g A) =
    twistedGauge β A * emptyRead A := by
  rw [vacuum_spectral b,vacuum_spectral b,twisted_invariant,← gaugeConj_overlap,
    magnitude,magnitude,gaugeConj_det]

theorem sector_invariant :
    sectorDensity β (gaugeMove g A) = sectorDensity β A := by
  rw [sectorDensity,sectorDensity,twisted_invariant,← gaugeConj_overlap,gaugeConj_mass]

theorem spread_invariant : spreadDensity β r (gaugeMove g A) = spreadDensity β r A := by
  rw [spread_formula b,spread_formula b,twisted_invariant]
  by_cases e : twistedGauge β A = 0
  · rw [e,zero_mul,zero_mul]
  rw [site_invariant b g A e]

theorem sampled_identity (h k : C(UnitBox,ℝ)) :
    sampledPair h k β A = Complex.ofReal (twistedGauge β A *
      siteForm (XuGap.MagneticGrid.siteWeight A) (sampleBox b.n h) (sampleBox b.n k)) := by
  rw [sampledPair,reading_sum,one_pow,one_mul,actual_site_form,config_sum,Complex.ofReal_mul]

theorem sampled_invariant (h k : C(UnitBox,ℝ)) :
    sampledPair h k β (gaugeMove g A) = sampledPair h k β A := by
  rw [sampled_identity b,sampled_identity b,twisted_invariant]
  by_cases e : twistedGauge β A = 0
  · rw [e,zero_mul,zero_mul]
  rw [site_invariant b g A e]

theorem physical_invariant {P : Programme} {X : Xi.Auxiliary P} {f k : GoT.Test}
    (t : Profiles X.d f k) {i : ℕ} (a : 2*X.d ≤ P.tr.side i)
    (N : ℕ) (z : Site (X.size N) → SU2) (U : Config (X.size N)) :
    originalDensity X i N f k (gaugeMove z U) = originalDensity X i N f k U := by
  rw [original_reading t a,original_reading t a,sampled_invariant (X.lattice N)]

end ExactContacts.Marked
