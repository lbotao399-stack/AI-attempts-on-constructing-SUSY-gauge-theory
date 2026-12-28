import BareLinks

/-!
# Borel overlap and occupation on the entire configuration space
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)

def bareEntries (M : Op n) : Entries n := M

theorem sum_borel (n : ℕ) :
    Measurable (fun M : Entries n =>
      bareEntries (∑' k, (signCoeff k:ℂ) • (slack (Matrix.of M))^k)) := by
  have b (I : Type) [Fintype I] : PolishSpace (I → I → ℂ) := by
    constructor
  letI : PolishSpace (Entries n) := b (Slot n)
  let f := fun k (M : Entries n) => bareEntries ((signCoeff k:ℂ) • (slack (Matrix.of M))^k)
  have h (k : ℕ) : Measurable (f k) :=
    (show Continuous (f k) from summand_continuous n k).measurable
  exact borel_sum f h

theorem periodic_borel (n : ℕ) [NeZero n] :
    Measurable (fun U : Config n => bareEntries (fineOccupied (seam U) 1)) := by
  have c : Continuous (fun U : Config n => bareEntries (fineKernel (seam U) 1)) :=
    (continuous_kernel _).comp (continuous_seam n)
  have e := (sum_borel n).comp c.measurable
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [bareEntries,fineOccupied,polarity,smul_apply,add_apply,mul_apply,smul_eq_mul]
  refine measurable_const.mul (measurable_const.add (Finset.measurable_sum _ fun r _ => ?_))
  exact (measurable_const.mul ((measurable_pi_apply r).comp
    ((measurable_pi_apply i).comp c.measurable))).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp e))

def plusKet (n : ℕ) := ((roster_exists (physicalPlus n) pair_plus).choose_spec.some).ket

def fineKet (U : Config n) [NeZero n] := ((periodic_order U).choose_spec.some).ket

theorem plus_choice (n : ℕ) : ∃ m, ∃ y : Roster (physicalPlus n) m, plusKet n = y.ket :=
  ⟨_,(roster_exists (physicalPlus n) pair_plus).choose_spec.some,rfl⟩

theorem fine_choice (U : Config n) [NeZero n] :
    ∃ k, ∃ y : Roster (periodicSpace U) k, fineKet U = y.ket :=
  ⟨_,(periodic_order U).choose_spec.some,rfl⟩

theorem measurable_reading [NeZero n] (F : State n → ℝ) (c : Continuous F) :
    Measurable (fun U : Config n => F (fineKet U)) :=
  measured_ket (periodic_borel n) _ (fun z => fine_choice z) c

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sum_borel
#print axioms XuGap.MagneticGrid.periodic_borel
#print axioms XuGap.MagneticGrid.plus_choice
#print axioms XuGap.MagneticGrid.fine_choice
#print axioms XuGap.MagneticGrid.measurable_reading
