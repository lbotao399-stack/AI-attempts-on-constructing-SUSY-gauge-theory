import ExactContacts.Density

/-!
# Positivity and a quantitative bound under the original Haar integral

For any one configuration with a detected quartet, an open set of
strictly positive Haar measure has density at least half the value
there. Neither factor in the lower bound is asserted uniform.
-/

noncomputable section
open scoped ComplexOrder
open MeasureTheory LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Marked

theorem haar_open (n : ℕ) : Measure.IsOpenPosMeasure (linkMeasure n) := by
  have a : Measure.IsOpenPosMeasure (gaugeHaar : Measure SU2) :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ]; norm_num)
  letI : ∀ _ : Link n, Measure.IsOpenPosMeasure gaugeHaar := fun _ => a
  unfold linkMeasure
  exact Measure.pi.isOpenPosMeasure _

theorem haar_volume {n : ℕ} {E : Set (Config n)} (a : IsOpen E) (b : E.Nonempty) :
    0 < (linkMeasure n).real E := by
  letI := haar_open n
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact ENNReal.toReal_pos (a.measure_pos (linkMeasure n) b).ne' (measure_lt_top _ _).ne

variable {P : Programme} {X : Auxiliary P} (i N : ℕ) {f g : GoT.Test}
  (t : Profiles X.d f g)
include t

theorem lower_on {E : Set (Config (X.size N))} (h : MeasurableSet E) {b : ℝ}
    (a : ∀ U ∈ E, b ≤ (density X i N f g U).re) :
    (linkMeasure (X.size N)).real E * b ≤ total X i N f g := by
  letI : IsProbabilityMeasure (linkMeasure (X.size N)) := by unfold linkMeasure; infer_instance
  have c := finite X i N f g
  have e := setIntegral_mono_on (integrableOn_const.mpr (.inr (measure_lt_top _ _)))
    c.integrableOn h a
  rw [setIntegral_const,smul_eq_mul] at e
  exact e.trans (setIntegral_le_integral c (.of_forall fun U =>
    (Complex.nonneg_iff.mp (density_nonnegative i N t U)).1))

theorem neighbourhood {U : Config (X.size N)} (h : U ∈ event X i N f g) :
    ∃ E : Set (Config (X.size N)), U ∈ E ∧ IsOpen E ∧ E ⊆ event X i N f g ∧
      0 < (linkMeasure (X.size N)).real E ∧
      (linkMeasure (X.size N)).real E * ((density X i N f g U).re / 2) ≤ total X i N f g := by
  let b := (density X i N f g U).re / 2
  let E := {V | b < (density X i N f g V).re}
  have c := (event_iff i N t U).mp h
  have a : IsOpen E :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (density_continuous X i N f g))
  have e : U ∈ E := half_lt_self c
  exact ⟨E,e,a,fun V m => (event_iff i N t V).mpr ((half_pos c).trans m),
    haar_volume a ⟨U,e⟩,lower_on i N t a.measurableSet (fun _ v => le_of_lt v)⟩

theorem total_pos_iff : 0 < total X i N f g ↔ (event X i N f g).Nonempty := by
  constructor
  · intro a
    by_contra e
    have z : density X i N f g = 0 := funext fun U => by
      exact not_ne_iff.mp (fun x => e ⟨U,(density_ne i N t U).mp x⟩)
    simp [total,z] at a
  rintro ⟨U,h⟩
  obtain ⟨E,_,_,_,b,c⟩ := neighbourhood i N t h
  exact (mul_pos b (half_pos ((event_iff i N t U).mp h))).trans_le c

theorem total_haar_iff :
    0 < total X i N f g ↔ 0 < (linkMeasure (X.size N)).real (event X i N f g) := by
  rw [total_pos_iff i N t]
  refine ⟨haar_volume (event_open i N t),fun a => ?_⟩
  by_contra e
  rw [Set.not_nonempty_iff_eq_empty.mp e] at a
  simp at a

end ExactContacts.Marked
