import XuGap.WardImbalanceKernel
import XuGap.WardImbalanceOccurrence

/-!
# Real projections and exact mass on an arbitrary singleton
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def project (s a : ℝ) := ∫ U, line s a (indexValue r U) ∂law r m

def atom (a : ℤ) := ∫ U, spot a (indexValue r U) ∂law r m

theorem spot_equal (j a : ℤ) :
    spot a j = if j = a then 1 else 0 := by
  by_cases h : j = a
  · simp [spot,occupied,h]
  simp [spot,occupied,sub_eq_zero,h]

theorem atom_eq (a : ℤ) :
    atom r m a = ∫ U, if indexValue r U = a then (1:ℝ) else 0 ∂law r m := by
  unfold atom
  simp_rw [spot_equal]

variable (hm : 0 < m)
include hm

theorem line_int (s a : ℝ) :
    Integrable (fun U => line s a (indexValue r U)) (law r m) :=
  integrable_charge r m hm (f := line s a) (by unfold line; fun_prop)

theorem spot_int (a : ℤ) :
    Integrable (fun U => spot a (indexValue r U)) (law r m) := by
  unfold spot
  simp_rw [← Int.cast_sub,int_event,Int.cast_sub]
  exact integrable_charge r m hm (f := fun x => 1 - min 1 ((x - a)^2)) (by fun_prop)

theorem project_zero (a : ℝ) : project r m 0 a = 1 := by
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  simp [project,line]

#print axioms XuGap.WardImbalance.project
#print axioms XuGap.WardImbalance.atom
#print axioms XuGap.WardImbalance.spot_equal
#print axioms XuGap.WardImbalance.atom_eq
#print axioms XuGap.WardImbalance.line_int
#print axioms XuGap.WardImbalance.spot_int
#print axioms XuGap.WardImbalance.project_zero

end XuGap.WardImbalance
