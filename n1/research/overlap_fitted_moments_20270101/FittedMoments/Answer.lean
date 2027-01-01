import FittedMoments.Correction

/-! A bound on the original response. There is one product term and one correction per marked field. -/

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
open LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Xi
open LatticeGap.Xi
open OddVacuum
namespace FittedMoments

variable {r : ActualU1FiniteRegulator} {j : ℕ} {ι : Type}
    {F : ι → Insertion r.geometry.n} {d : ι → ℕ} {C : ι → ℝ} {w : List ι}

theorem budget_response (u : Window r j) (p : ∀ x ∈ w, Budget r (d x) (C x) (F x))
    (b : (w.map d).sum ≤ 6*j) :
    Budget r (w.map d).sum (((w.length:ℝ)+1) * price r j C w)
      (OrderedIndex.response r (w.map F)) := by
  have c := correct u p (unit r 0) (by rwa [zero_add])
  rw [zero_add,mul_one] at c
  refine ((prod u p b).sub c).enlarge le_rfl ?_
  exact le_of_eq (by ring)

theorem response_bound (u : Window r j) (p : ∀ x ∈ w, Budget r (d x) (C x) (F x))
    (b : (w.map d).sum ≤ 6*j) :
    ‖bad r (OrderedIndex.response r (w.map F))‖ ≤
      cost j * ((w.length:ℝ)+1) * (w.map C).prod *
        (factor r j ^ w.length * sizeAt r j) := by
  refine ((budget_response u p b).anomaly u b).trans_eq ?_
  rw [split_price]
  ring

end FittedMoments

#print axioms FittedMoments.budget_response
#print axioms FittedMoments.response_bound
