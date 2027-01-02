import ExactContacts.Disjoint

/-!
# The two positive measures on the original link space

The marked measure includes both copies of the prescribed physical
coefficient. Its total is the undivided numerator after alignment.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory
open scoped ComplexOrder

def vacuumLaw (n : ℕ) [NeZero n] (β : ℝ) : Measure (Config n) :=
  (linkMeasure n).withDensity fun U => ENNReal.ofReal (twistedGauge β U * emptyRead U)

theorem vacuum_mass (e : Even n) {β : ℝ} (h : 0 ≤ β) :
    vacuumLaw n β Set.univ = ENNReal.ofReal (Magnetic.vacuum n β 0).re := by
  rw [vacuumLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,vacuum_on_links e]
  exact (ofReal_integral_eq_lintegral_ofReal (vacuum_integrable h)
    (.of_forall fun U => mul_nonneg (gauge_positive _ _) (empty_bound _).1)).symm

variable {P : Programme} (X : Auxiliary P) (i N : ℕ) (f g : GoT.Test)

def markedLaw : Measure (Config (X.size N)) :=
  (linkMeasure (X.size N)).withDensity fun U =>
    ENNReal.ofReal ((X.Z i N * P.tr.a N)^2 * (density X i N f g U).re)

variable {X f g} (t : Profiles X.d f g)
include t

theorem vacuum_event :
    vacuumLaw (X.size N) (P.tr.β i N) (event X i N f g) = 0 := by
  have s := (event_open i N t).measurableSet
  rw [vacuumLaw,withDensity_apply _ s]
  refine (setLIntegral_congr_fun (g := fun _ => 0) s (.of_forall ?_)).trans lintegral_zero
  intro U h
  rw [vacuum_killed i N h,ENNReal.ofReal_zero]

theorem marked_mass : markedLaw X i N f g Set.univ =
    ENNReal.ofReal ((X.Z i N * P.tr.a N)^2 * total X i N f g) := by
  rw [markedLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,total,
    ← integral_const_mul]
  exact (ofReal_integral_eq_lintegral_ofReal ((finite X i N f g).const_mul _)
    (.of_forall fun U => mul_nonneg (sq_nonneg _)
      (Complex.nonneg_iff.mp (density_nonnegative i N t U)).1)).symm

theorem marked_complement : markedLaw X i N f g (event X i N f g)ᶜ = 0 := by
  rw [markedLaw,withDensity_apply _ (event_open i N t).measurableSet.compl]
  refine (setLIntegral_congr_fun (g := fun _ => 0) (event_open i N t).measurableSet.compl
    (.of_forall ?_)).trans lintegral_zero
  intro U h
  rw [not_ne_iff.mp (mt (density_ne i N t U).mp h),Complex.zero_re,mul_zero,ENNReal.ofReal_zero]

theorem separated_laws :
    (vacuumLaw (X.size N) (P.tr.β i N)).MutuallySingular (markedLaw X i N f g) :=
  ⟨event X i N f g,(event_open i N t).measurableSet,vacuum_event i N t,marked_complement i N t⟩

end ExactContacts.Marked
