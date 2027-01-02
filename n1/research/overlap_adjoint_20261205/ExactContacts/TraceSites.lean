import ExactContacts.RankMeasure
import ExactContacts.NativeMarks
import ScatterGauge

/-!
# The Fock site measure in terms of the diagonal of the projection

The coefficient at an equal site but two different colours is
retained. Only the repeated site-colour is absent.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory

def spinTrace (D : Op n) (x : Site n) : ℝ :=
  ∑ c : Fin 3, (zeroProjection D (first (x,c)) (first (x,c))).re

def traceRow (D : Op n) (x : Site n) := unitMass D * spinTrace D x

omit [NeZero n] in
theorem traceRow_sum {D : Op n} (r : Reachable D) :
    (∑ x : Site n, traceRow D x) = 2 * unitMass D := by
  have a := sum_two r
  rw [Fintype.sum_prod_type] at a
  simpa only [traceRow,spinTrace,Finset.mul_sum,marginal_mass r] using a

variable (b : Geometry) {β : ℝ} {U : Config b.n} (h : twistedGauge β U ≠ 0)
include h

theorem native_entry (p q : Point b.n) :
    pairEntry U p q = twoWeight (Magnetic.overlap U) p q := by
  have e : Magnetic.gaugeDensity β U ≠ 0 := (gauge_eq β U) ▸ h
  have a := magnetic_reachable e
  rw [pairEntry,bareEntry,← double_mass,coefficient b.even h]
  split
  next d => subst q; rw [norm_zero,two_same a]
  next d =>
    rw [spectral_pair b e d,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (two_nonnegative a _ _)]

theorem site_trace (x : Site b.n) :
    oneEnd (XuGap.MagneticGrid.siteWeight U) x = traceRow (Magnetic.overlap U) x := by
  have e : Magnetic.gaugeDensity β U ≠ 0 := (gauge_eq β U) ▸ h
  rw [oneEnd,traceRow,spinTrace,Finset.mul_sum]
  simp only [XuGap.MagneticGrid.siteWeight,native_entry b h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have k := marginal_mass (magnetic_reachable e) (x,c)
  rwa [Fintype.sum_prod_type] at k

theorem site_total :
    bothEnds (XuGap.MagneticGrid.siteWeight U) = 2 * unitMass (Magnetic.overlap U) := by
  have e : Magnetic.gaugeDensity β U ≠ 0 := (gauge_eq β U) ▸ h
  simp only [bothEnds,site_trace b h,traceRow_sum (magnetic_reachable e)]

end ExactContacts.Marked
