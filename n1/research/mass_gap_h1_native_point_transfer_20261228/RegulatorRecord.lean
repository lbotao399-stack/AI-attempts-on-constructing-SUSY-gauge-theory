import D4Bridge.RegulatorLift
import D4Bridge.RegulatorMoment
import D4Bridge.PeriodDeficit

/-! For every finite set of rows and starting index, remember the smallest attainable maximum as an infimum. The record does not choose a minimizing cutoff. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω]
    (w : ℕ → ℕ → Ω → ℝ≥0∞) (mw : ∀ i k, Measurable (w i k))

abbrev RowRecord := (Finset ℕ × ℕ) → ℝ≥0∞
abbrev RowSample := RowRecord × (ℕ → ℝ≥0∞)

def regulatorRecord (x : Ω) : RowRecord :=
  fun q => ⨅ k : ℕ, q.1.sup (fun i => w i (q.2+k) x)

def regulatorSample (k : ℕ) (x : Ω) : RowSample :=
  (regulatorRecord w x, fun i => w i k x)

theorem finite_peak_continuous (s : Finset ℕ) :
    Continuous (fun z : ℕ → ℝ≥0∞ => s.sup z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using
      (continuous_const : Continuous (fun _ : ℕ → ℝ≥0∞ => (⊥ : ℝ≥0∞)))
  | @insert i s hi ih =>
    simp only [Finset.sup_insert]
    exact (continuous_apply i).sup ih

include mw in
theorem record_measurable : Measurable (regulatorRecord w) := by
  refine measurable_pi_lambda _ fun q => Measurable.iInf fun k => ?_
  exact (finite_peak_continuous q.1).measurable.comp
    (measurable_pi_lambda _ fun i => mw i (q.2+k))

include mw in
theorem sample_measurable (k : ℕ) : Measurable (regulatorSample w k) :=
  (record_measurable w mw).prodMk (measurable_pi_lambda _ fun i => mw i k)

def compatibleRows (z : RowSample) : Prop :=
  ∀ q : Finset ℕ × ℕ, z.1 q ≤ q.1.sup z.2

omit [MeasurableSpace Ω] in
theorem eventual_compatibility (q : Finset ℕ × ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ x, (regulatorSample w k x).1 q ≤
      q.1.sup (regulatorSample w k x).2 := by
  filter_upwards [eventually_ge_atTop q.2] with k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact fun x => iInf_le (fun n => q.1.sup (fun i => w i (q.2+n) x)) j

#print axioms XuGap.NativeSchwartz.RowRecord
#print axioms XuGap.NativeSchwartz.RowSample
#print axioms XuGap.NativeSchwartz.regulatorRecord
#print axioms XuGap.NativeSchwartz.regulatorSample
#print axioms XuGap.NativeSchwartz.finite_peak_continuous
#print axioms XuGap.NativeSchwartz.record_measurable
#print axioms XuGap.NativeSchwartz.sample_measurable
#print axioms XuGap.NativeSchwartz.compatibleRows
#print axioms XuGap.NativeSchwartz.eventual_compatibility
end XuGap.NativeSchwartz
