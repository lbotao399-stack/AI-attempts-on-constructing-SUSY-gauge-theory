import ExactContacts.TraceSites
import ExactContacts.TorusMetric
import ExactContacts.NativeVacuum

/-!
# Continuity of the determinant times the mode occupation

The projection alone can be discontinuous at a rank change.
Continuity is asserted for the weighted quantity actually used
in the integral, with the gauge collar included.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory

def linkEntry (β : ℝ) (p q : Point n) (U : Config n) :=
  twistedGauge β U * pairEntry U p q

def traceDensity (β : ℝ) (x : Site n) (U : Config n) :=
  twistedGauge β U * traceRow (Magnetic.overlap U) x

def sectorDensity (β : ℝ) (U : Config n) :=
  twistedGauge β U * unitMass (Magnetic.overlap U)

variable (b : Geometry) (β : ℝ)

theorem entry_continuous (p q : Point b.n) : Continuous (linkEntry β p q) := by
  by_cases t : p = q
  · rw [show linkEntry β p q = fun _ => 0 from funext fun U => by rw [linkEntry,t,pair_repeat,mul_zero]]
    exact continuous_const
  have k (U : Config b.n) : linkEntry β p q U =
      Magnetic.gaugeDensity β U *
        (gaussian (LatticeDag.Periodic.extension U 0) (mark p * mark q)).re := by
    rw [linkEntry,gauge_eq]
    by_cases h : Magnetic.gaugeDensity β U = 0
    · rw [h,zero_mul,zero_mul]
    rw [LatticeDag.Periodic.extension_eq h,majorana_zero,spectral_pair b h t,
      Complex.ofReal_re,native_entry b ((gauge_eq β U).trans_ne h)]
  rw [funext k]
  exact (LatticeDag.Periodic.gaugeDensity_continuous _).mul (Complex.continuous_re.comp
    ((continuous_gaussian _).comp (LatticeDag.Periodic.extension_continuous 0)))

theorem trace_density (x : Site b.n) (U : Config b.n) :
    traceDensity β x U = ∑ c : Fin 3, ∑ q : Point b.n, linkEntry β (x,c) q U := by
  by_cases h : twistedGauge β U = 0
  · simp [traceDensity,linkEntry,h]
  have a := magnetic_reachable ((gauge_eq β U) ▸ h)
  simp only [traceDensity,traceRow,spinTrace,linkEntry,native_entry b h,← Finset.mul_sum,
    marginal_mass a]

theorem trace_continuous (x : Site b.n) : Continuous (traceDensity β x) := by
  rw [funext (trace_density b β x)]
  exact continuous_finset_sum _ fun c _ => continuous_finset_sum _ fun q _ => entry_continuous b β _ _

theorem sector_density (U : Config b.n) :
    (∑ x, traceDensity β x U) = 2 * sectorDensity β U := by
  rw [sectorDensity]
  by_cases h : twistedGauge β U = 0
  · simp [traceDensity,h]
  have a := magnetic_reachable ((gauge_eq β U) ▸ h)
  simp only [traceDensity,← Finset.mul_sum,traceRow_sum a,mul_left_comm]

theorem sector_continuous : Continuous (sectorDensity (n:=b.n) β) := by
  have e (U : Config b.n) : sectorDensity β U = (∑ x, traceDensity β x U)/2 := by
    rw [sector_density b β]; ring
  rw [funext e]
  exact (continuous_finset_sum _ fun _ _ => trace_continuous b β _).div_const _

end ExactContacts.Marked
