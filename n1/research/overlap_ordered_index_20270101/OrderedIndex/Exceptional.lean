import OrderedIndex.Average

/-! Integrability and evaluation of the exceptional part follow by a difference of two genuine ordered measurements. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
open LatticeCharacter
open LatticeDag.Compact MeasureTheory
namespace OrderedIndex

/-- Keep the original integrand precisely on the exceptional index class. -/
def exceptional (r : ActualU1FiniteRegulator) (A : Insertion r.geometry.n) (U : r.gaugeConfig) : ℂ :=
  if (4 : ℤ) ∣ indexValue r U then 0 else density r A U

def bad (r : ActualU1FiniteRegulator) (A : Insertion r.geometry.n) : ℂ :=
  (∫ U, exceptional r A U ∂linkMeasure r.geometry.n) /
    denominator (n := r.geometry.n) r.beta 0

variable (r : ActualU1FiniteRegulator) {A B : Insertion r.geometry.n}

theorem exceptional_eq (A : Insertion r.geometry.n) (U : r.gaugeConfig) :
    exceptional r A U = (2 : ℂ)⁻¹ * (density r A U - density r (rotated A) U) := by
  unfold exceptional density rotated
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [ha]
  rw [dichotomy r U ha]
  split <;> ring

theorem exceptional_integrable (ha : A ∈ Good r.geometry.n) :
    Integrable (exceptional r A) (linkMeasure r.geometry.n) := by
  rw [funext (exceptional_eq r A)]
  exact ((density_integrable r ha).sub (density_integrable r (good_rotated ha))).const_mul _

theorem twice_bad (ha : A ∈ Good r.geometry.n) :
    2 * bad r A = average r A - average r (rotated A) := by
  rw [bad, funext (exceptional_eq r A), integral_const_mul,
      integral_sub (density_integrable r ha) (density_integrable r (good_rotated ha))]
  unfold average expect density
  ring

theorem bad_zero {tr : Trajectory} {i N : ℕ} (d : divisible tr i N)
    (A : Insertion (tr.size i N)) : bad (regulator tr i N) A = 0 := by
  have h : exceptional (regulator tr i N) A = 0 := by
    funext U
    by_cases ha : gaugeDensity (tr.β i N) U = 0
    · simp [exceptional, density, regulator, ha]
    · exact if_pos (d U ha)
  rw [bad, h, Pi.zero_def, integral_zero, zero_div]

end OrderedIndex

#print axioms OrderedIndex.exceptional_eq
#print axioms OrderedIndex.exceptional_integrable
#print axioms OrderedIndex.twice_bad
#print axioms OrderedIndex.bad_zero
