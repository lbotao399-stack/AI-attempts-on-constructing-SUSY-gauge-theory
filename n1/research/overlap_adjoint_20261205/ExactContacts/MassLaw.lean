import ExactContacts.MassTests

/-!
# A genuine probability on the original links at every positive mass
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

def probeLaw (n : ℕ) [NeZero n] (β m : ℝ) : Measure (Config n) :=
  (linkMeasure n).withDensity fun U =>
    ENNReal.ofReal (probe β m U / (Magnetic.vacuum n β m).re)

variable (b : Geometry) (β : ℝ) {m : ℝ} (u : 0 ≤ m) (v : m ≤ 1)
  (w : 0 < (Magnetic.vacuum b.n β m).re)

include u v w in
theorem probe_probability : IsProbabilityMeasure (probeLaw b.n β m) := by
  constructor
  rw [probeLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal ((probe_integrable b β u v).div_const _)
      (.of_forall fun U => div_nonneg (probe_nonneg β m U) w.le),
    integral_div,←probe_value b β u v,div_self w.ne',ENNReal.ofReal_one]

include u v w in
theorem probability_reading (R : Config b.n → ℝ) :
    (∫ U, R U ∂probeLaw b.n β m) =
      (∫ U, probe β m U * R U ∂linkMeasure b.n) / (Magnetic.vacuum b.n β m).re := by
  rw [probeLaw,integral_withDensity_eq_integral_toReal_smul
    (((probe_continuous b β u v).div_const _).measurable.ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top) R,←integral_div]
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (probe_nonneg β m U) w.le),smul_eq_mul,div_mul_eq_mul_div]

include u v w in
theorem probability_finite {R : Config b.n → ℝ}
    (h : Integrable (fun U => probe β m U * R U) (linkMeasure b.n)) :
    Integrable R (probeLaw b.n β m) := by
  rw [probeLaw,integrable_withDensity_iff
    (((probe_continuous b β u v).div_const _).measurable.ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (h.div_const (Magnetic.vacuum b.n β m).re).congr (.of_forall fun U => ?_)
  simp only [ENNReal.toReal_ofReal (div_nonneg (probe_nonneg β m U) w.le),
    mul_div_assoc',mul_comm]

variable {P : Programme} (X : Xi.Auxiliary P) (i N : ℕ)

include u v in
theorem massive_positive : 0 < (Magnetic.vacuum (X.size N) (P.tr.β i N) m).re :=
  (MagneticVacuum.original_pos X i N).trans_le (vacuum_order (X.lattice N) _ le_rfl u v)

include u v in
theorem auxiliary_probability : IsProbabilityMeasure (probeLaw (X.size N) (P.tr.β i N) m) :=
  probe_probability (X.lattice N) _ u v (massive_positive u v X i N)

end ExactContacts.Marked
