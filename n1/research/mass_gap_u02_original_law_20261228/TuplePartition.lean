import XuGap.TupleVacuum
import XuGap.ActualU1FiniteWellDefined

/-!
# The original vacuum normalizes every cutoff request

These equalities use the actual stage expressions under their original
Haar integral. For arbitrary functions equality uses the Bochner integral
convention. For physical rows integrability is supplied by U01.
-/

noncomputable section
open MeasureTheory Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n k : ℕ} [NeZero n]

theorem tuple_denominator (n : ℕ) [NeZero n] (β : ℝ) :
    denominator (n := n) β masslessTuning = (majoranaPartition n β : ℂ) := by
  rw [denominator,← tupleConfig_integral,← majoranaPartition_complex]
  simp only [tupleConfig_weight,masslessTuning]

theorem tuple_numerator (β : ℝ) (f : Config n → Fin k → Slot n → ℂ) :
    numerator β masslessTuning k f =
      ∫ U, rowDensity β (fun _ => 1) (fun V => tupleRows (f (tupleConfig n V))) U ∂boxHaar n := by
  rw [numerator,← tupleConfig_integral]
  simp only [tupleConfig_insertion,masslessTuning,rowDensity,mul_one]

theorem actualU1_partition (r : ActualU1FiniteRegulator) :
    actualU1VacuumDenominator r = (majoranaPartition r.geometry.n r.beta : ℂ) :=
  tuple_denominator r.geometry.n r.beta

theorem actualU1_partition_pos (r : ActualU1FiniteRegulator) :
    0 < (actualU1VacuumDenominator r).re ∧ (actualU1VacuumDenominator r).im = 0 := by
  rw [actualU1_partition,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨majoranaPartition_pos r.geometry.even _,rfl⟩

theorem actualU1_partition_ne (r : ActualU1FiniteRegulator) :
    actualU1VacuumDenominator r ≠ 0 := by
  rw [actualU1_partition]
  exact majoranaPartition_complex_ne r.geometry.even _

theorem actualU1_empty_unit (r : ActualU1FiniteRegulator) :
    actualU1SourceFunctional r (actualU1EmptyRequest r) = 1 :=
  fixed_empty_expectation r (actualU1_partition_ne r)

theorem actualU1_source_transfer (r : ActualU1FiniteRegulator)
    (q : ActualU1FiniteSourceRequest r) :
    actualU1SourceFunctional r q = rowMean r.beta (fun _ => 1)
      (fun U => tupleRows (q.rows (tupleConfig r.geometry.n U))) := by
  rw [actualU1_finite_source_literal,fixed_source_same_denominator,tuple_numerator,
    tuple_denominator,rowMean]

theorem actualU1_cutoff_transfer (s : ActualU1FiniteStages) (j : ℕ)
    (q : ActualU1FiniteSourceRequest (s j)) :
    actualU1CutoffSource s j q = rowMean (s j).beta (fun _ => 1)
      (fun U => tupleRows (q.rows (tupleConfig (s j).geometry.n U))) :=
  actualU1_source_transfer _ _

theorem actualU1_missing_zero (r : ActualU1FiniteRegulator)
    (q : ActualU1FiniteSourceRequest r) (h : ¬ fitsDegree r.geometry.n q.degree) :
    actualU1SourceFunctional r q = 0 := by
  rw [actualU1_source_transfer,rowMean_missing _ _ _ h]

end XuGap

#print axioms XuGap.tuple_denominator
#print axioms XuGap.tuple_numerator
#print axioms XuGap.actualU1_partition
#print axioms XuGap.actualU1_partition_pos
#print axioms XuGap.actualU1_partition_ne
#print axioms XuGap.actualU1_empty_unit
#print axioms XuGap.actualU1_source_transfer
#print axioms XuGap.actualU1_cutoff_transfer
#print axioms XuGap.actualU1_missing_zero
