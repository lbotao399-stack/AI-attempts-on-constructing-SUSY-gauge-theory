import ExactContacts.NativeGauge
import ExactContacts.Magnetic
import FineInner
import BareReadings

/-!
# The original periodic divisor with the reference orientation

The product identity extends through the boundary of the gauge
support. It does not divide by a fieldwise Pfaffian.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory

theorem empty_real (U : Config n) : ⟪plusKet n,fineKet U⟫_ℂ = (emptyRead U : ℂ) := by
  obtain ⟨_,x,a⟩ := plus_choice n
  obtain ⟨_,y,b⟩ := fine_choice U
  rw [emptyRead,a,b]
  exact Complex.ext rfl (vacuum_sign x y).2.2

theorem vacuum_density (e : Even n) (β : ℝ) (U : Config n) :
    (Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U 0 1 =
      ((twistedGauge β U * emptyRead U : ℝ) : ℂ) := by
  rw [← gauge_eq,Complex.ofReal_mul]
  by_cases h : twistedGauge β U = 0
  · simp [h]
  rw [LatticeDag.Exchange.magnetic_eq,majorana_zero,read_all,map_one,gaussian_empty,
    ← empty_real,periodic_pfaffian e h,overlap_eq]

theorem vacuum_on_links (e : Even n) (β : ℝ) :
    (Magnetic.vacuum n β 0).re =
      ∫ U, twistedGauge β U * emptyRead U ∂linkMeasure n := by
  simp only [Magnetic.vacuum,Magnetic.integral,vacuum_density e]
  exact congrArg Complex.re (integral_ofReal (𝕜 := ℂ) (μ := linkMeasure n)
    (f := fun U => twistedGauge β U * emptyRead U))

variable {β : ℝ} (h : 0 ≤ β)
include h

theorem vacuum_cap (U : Config n) : twistedGauge β U * emptyRead U ≤ Real.exp β ^ (6*n^4) :=
  (mul_le_mul_of_nonneg_left (empty_bound U).2 (gauge_positive β U)).trans
    ((mul_one _).le.trans (gauge_ceiling β h U))

theorem vacuum_integrable :
    Integrable (fun U => twistedGauge β U * emptyRead U) (linkMeasure n) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  refine (integrable_const (Real.exp β ^ (6*n^4))).mono'
    ((measurable_twisted β).mul (empty_meas n)).aestronglyMeasurable ?_
  exact .of_forall fun U => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gauge_positive _ _) (empty_bound _).1)]
    exact vacuum_cap h U

theorem vacuum_price (e : Even n) :
    (Magnetic.vacuum n β 0).re ≤ Real.exp β ^ (6*n^4) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  rw [vacuum_on_links e]
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono (vacuum_integrable (n := n) h) (integrable_const _) (fun U => vacuum_cap h U)

end ExactContacts.Marked
