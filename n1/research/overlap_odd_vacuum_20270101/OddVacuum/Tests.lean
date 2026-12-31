import OddVacuum.Witness
import OddVacuum.TwoOrders

/-! Unit coefficient tests include every literal probe. The anomaly norm lies between the same Taylor reading divided by a power of the volume and a fixed multiple of that reading. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
namespace OddVacuum

open LatticeDag.Compact

variable (r : ActualU1FiniteRegulator) {j : ℕ}

def UnitTest (r : ActualU1FiniteRegulator) (j : ℕ) (A : Insertion r.geometry.n) : Prop :=
  A ∈ Good r.geometry.n ∧ ∀ U, A U ∈ room r.geometry.n (6*j) ∧ totalCoeffs (A U) ≤ 1

def Upper (r : ActualU1FiniteRegulator) (j : ℕ) (B : ℝ) : Prop :=
  ∀ A, UnitTest r j A → ‖bad r A‖ ≤ B

theorem test_unit (xs : List (Slot r.geometry.n)) (h : xs.length = j) :
    UnitTest r j (testWord r xs) := by
  refine ⟨good_const _,fun U => ⟨basic ?_,?_⟩⟩
  · rw [pairs_length,h]; omega
  · rw [testWord,total_is_weight,weighted_mon]
    simp

theorem upper (hn : EvenBox r.geometry.n) (o : Odd j) (c : Slack r.geometry.n j) :
    Upper r j (cost j * sizeAt r j) := by
  rintro A ⟨g,h⟩
  have k := integrated r hn o c g (fun U => (h U).1) le_rfl (fun U => (h U).2)
  rwa [mul_one] at k

theorem lower (o : Odd j) {B : ℝ} (b : Upper r j B) :
    (j.factorial:ℝ) * sizeAt r j ≤ (6*(r.geometry.n:ℝ)^4)^j * B := by
  obtain ⟨xs,l,_,h⟩ := literal r o
  have a := b _ (test_unit r _ l)
  rw [← global_jet,jetAt,norm_mul,Complex.norm_natCast,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left a (by positivity))

end OddVacuum

#print axioms OddVacuum.test_unit
#print axioms OddVacuum.upper
#print axioms OddVacuum.lower
