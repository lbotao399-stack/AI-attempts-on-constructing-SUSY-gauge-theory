import OrderedIndex.Room
import BoundaryWords.DegreeCost
import BoundaryWords.RelativePolynomial

/-! The filtration on raw words gives the ordinary total coefficient cost after ordering, including every lower contact. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
namespace OddVacuum

variable {n d j : ℕ} [NeZero n] {P : Obs n}

omit [NeZero n] in
theorem slots (a : P ∈ room n d) (b : d ≤ 6*j) :
    P ∈ upTo n (2*j) := by
  have e : room n d ≤ upTo n (2*j) := by
    apply Submodule.span_le.2
    rintro _ ⟨l,h,rfl⟩
    exact Submodule.subset_span ⟨l,by omega,rfl⟩
  exact e a

theorem weight_cancel {m : ℝ} (p : 0 < m) (b : m ≤ 1) (c : P ∈ upTo n (2*j)) :
    m^j * weighted m (order P) ≤ ((2*j).factorial:ℝ) * totalCoeffs P := by
  refine (mul_le_mul_of_nonneg_left (order_cost p b c) (pow_nonneg p.le _)).trans ?_
  rw [pow_mul, inv_pow,Real.sq_sqrt p.le,inv_pow,← mul_assoc,mul_left_comm,
      mul_inv_cancel₀ (pow_pos p _).ne',mul_one]

end OddVacuum

#print axioms OddVacuum.slots
#print axioms OddVacuum.weight_cancel
