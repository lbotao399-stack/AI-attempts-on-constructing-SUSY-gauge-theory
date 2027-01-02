import ExactContacts.SectorLaws

/-!
# The physical ratio and failure of vacuum reweighting

The two measures are both absolutely continuous with respect to
product Haar measure. Domination of the marked one by the vacuum
would force the whole measured signal to vanish.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory MagneticVacuum

variable {P : Programme} {X : Auxiliary P} {f g : GoT.Test}
    (i N : ℕ) (t : Profiles X.d f g)
include t

theorem event_mass :
    markedLaw X i N f g (event X i N f g) = markedLaw X i N f g Set.univ := by
  rw [← measure_add_measure_compl (event_open i N t).measurableSet,marked_complement i N t,
    add_zero]

theorem nonzero_law :
    markedLaw X i N f g ≠ 0 ↔ (event X i N f g).Nonempty := by
  rw [Ne,← Measure.measure_univ_eq_zero,marked_mass i N t,← Ne.eq_def,ENNReal.ofReal_ne_zero_iff,
    mul_pos_iff_of_pos_left (scale_pos X i N),total_pos_iff i N t]

theorem no_reweight :
    ¬ markedLaw X i N f g ≪ vacuumLaw (X.size N) (P.tr.β i N) ↔
      (event X i N f g).Nonempty := by
  rw [← nonzero_law i N t]
  constructor
  · intro h z
    rw [z] at h
    exact h (Measure.AbsolutelyContinuous.zero _)
  intro h a
  exact h (Measure.measure_univ_eq_zero.mp (by
    rw [← event_mass i N t]
    exact a (vacuum_event i N t)))

theorem ratio_of_masses (b : 2*X.d ≤ P.tr.side i) :
    X.pair i N f g = (((markedLaw X i N f g).real (event X i N f g) /
      (vacuumLaw (X.size N) (P.tr.β i N)).real Set.univ : ℝ) : ℂ) := by
  rw [pair_value N (aligned_pair X b) t,measureReal_def,measureReal_def,event_mass i N t,
    marked_mass i N t,vacuum_mass (X.lattice N).even (P.tr.β_nonneg i N),
    ENNReal.toReal_ofReal ((original_pos X i N).le),
    ENNReal.toReal_ofReal (mul_nonneg (scale_pos X i N).le (total_nonnegative i N t))]

theorem ratio_obstruction (b : 2*X.d ≤ P.tr.side i) :
    0 < (X.pair i N f g).re ↔
      ¬ markedLaw X i N f g ≪ vacuumLaw (X.size N) (P.tr.β i N) :=
  (pair_pos_iff N (aligned_pair X b) t).trans (no_reweight i N t).symm

end ExactContacts.Marked
