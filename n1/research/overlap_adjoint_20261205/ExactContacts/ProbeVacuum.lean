import ExactContacts.DeflatedOrder
import ExactContacts.SpreadCap

/-!
# The massive divisor on the same twisted Haar space
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable (b : Geometry) (β : ℝ) {m : ℝ}

def probe (β m : ℝ) (A : Config n) : ℝ :=
  twistedGauge β A * magnitude (deformed (Magnetic.overlap A) m)

theorem probe_nonneg (m : ℝ) (A : Config n) : 0 ≤ probe β m A :=
  mul_nonneg (gauge_positive _ _) (Real.sqrt_nonneg _)

theorem probe_gaussian (p : 0 ≤ m) (q : m ≤ 1) (A : Config b.n) :
    (probe β m A : ℂ) = (Magnetic.gaugeDensity β A : ℂ) *
      gaussian (LatticeDag.Periodic.extension A m) 1 := by
  rw [probe,gauge_eq,Complex.ofReal_mul]
  by_cases h : Magnetic.gaugeDensity β A = 0
  · simp [h]
  rw [LatticeDag.Periodic.extension_eq h,Magnetic.majorana,←deform_eq]
  rcases p.eq_or_lt with z|a
  · rw [←z,deformed_zero,empty_value b h]
  rw [mass_value b h a q]

theorem probe_continuous (p : 0 ≤ m) (q : m ≤ 1) :
    Continuous (probe (n:=b.n) β m) := by
  have h := (Complex.continuous_ofReal.comp
    (LatticeDag.Periodic.gaugeDensity_continuous (n:=b.n) β)).mul
      ((continuous_gaussian 1).comp (LatticeDag.Periodic.extension_continuous m))
  refine (Complex.continuous_re.comp h).congr fun U => ?_
  exact congrArg Complex.re (probe_gaussian b β p q U).symm

theorem probe_integrable (p : 0 ≤ m) (q : m ≤ 1) :
    Integrable (probe β m) (linkMeasure b.n) := by
  letI : IsProbabilityMeasure (linkMeasure b.n) := by unfold linkMeasure; infer_instance
  exact (probe_continuous b β p q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem probe_berezin (p : 0 ≤ m) (q : m ≤ 1) (A : Config b.n) :
    (Magnetic.gaugeDensity β A : ℂ) * Magnetic.berezin A m 1 = (probe β m A : ℂ) := by
  rw [probe_gaussian b β p q,LatticeDag.Exchange.magnetic_eq,read_all,map_one]
  by_cases h : Magnetic.gaugeDensity β A = 0
  · simp [h]
  rw [LatticeDag.Periodic.extension_eq h]

theorem probe_integral (p : 0 ≤ m) (q : m ≤ 1) :
    Magnetic.vacuum b.n β m = Complex.ofReal (∫ U, probe β m U ∂linkMeasure b.n) := by
  unfold Magnetic.vacuum Magnetic.integral
  simp_rw [probe_berezin b β p q]
  exact integral_ofReal

theorem probe_value (p : 0 ≤ m) (q : m ≤ 1) :
    (Magnetic.vacuum b.n β m).re = ∫ U, probe β m U ∂linkMeasure b.n := by
  rw [probe_integral b β p q,Complex.ofReal_re]

theorem probe_zero (A : Config b.n) :
    probe β 0 A = twistedGauge β A * emptyRead A :=
  Complex.ofReal_injective ((probe_berezin b β le_rfl zero_le_one A).symm.trans
    (vacuum_density b.even β A))

end ExactContacts.Marked
