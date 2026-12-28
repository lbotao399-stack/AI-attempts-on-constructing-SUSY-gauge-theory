import XuGap.RawSpan

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Linear readings over the actual finite law

The zero-density convention is automatic. All operations below
act on the same scalar multiple of the whole original ket.
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)

abbrev Family := r.gaugeConfig → Ket r.slots

def scalarWeight (U : r.gaugeConfig) :=
  (gaugeDensity r.beta U : ℂ) / XuGap.actualU1VacuumDenominator r

def weighted (W : Family r) : Family r := fun U => scalarWeight r U • W U

def density (W : Family r) (q : XuGap.ActualU1FiniteSourceRequest r)
    (U : r.gaugeConfig) := W U (blade (q.rows U))

def expectation (W : Family r) (q : XuGap.ActualU1FiniteSourceRequest r)
    (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) :=
  ∫ U in S, c U * density r W q U ∂linkMeasure r.geometry.n

def FiniteReading (W : Family r) : Prop :=
  ∀ q, InDomain r q → RawSum r (density r W q)

theorem weighted_apply (W : Family r) (U : r.gaugeConfig) (a : Bra r.slots) :
    weighted r W U a = scalarWeight r U * W U a := rfl

theorem density_original (q : XuGap.ActualU1FiniteSourceRequest r) :
    density r (weighted r original) q = sourceDensity r q := by
  funext U
  rw [density,weighted_apply,scalarWeight,sourceDensity,original,field_read,div_mul_eq_mul_div]

theorem same_integral (q : XuGap.ActualU1FiniteSourceRequest r)
    (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) :
    expectation r (weighted r original) q c S = tested r q c S := by
  rw [expectation,density_original]
  rfl

theorem original_reading : FiniteReading r (weighted r original) := by
  intro q hq
  rw [density_original]
  simpa only [one_mul] using RawSum.base q (fun _ => 1) hq (continuous_covered _ continuous_const)

theorem weight_ne {U : r.gaugeConfig} (h : gaugeDensity r.beta U ≠ 0) :
    scalarWeight r U ≠ 0 := by
  apply div_ne_zero (Complex.ofReal_ne_zero.mpr h)
  intro t
  have e := actual_partition_pos r
  rw [t] at e
  exact (lt_irrefl (0:ℝ)) e

#print axioms XuGap.OriginalMeasure.Occupied.weighted_apply
#print axioms XuGap.OriginalMeasure.Occupied.density_original
#print axioms XuGap.OriginalMeasure.Occupied.same_integral
#print axioms XuGap.OriginalMeasure.Occupied.original_reading
#print axioms XuGap.OriginalMeasure.Occupied.weight_ne

end XuGap.OriginalMeasure.Occupied
