import LatticeLinks.Support
import OrderedIndex.Relative

/-! There is no exceptional signed integral even before choosing a subsequence. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
namespace LatticeLinks

variable (r : ActualU1FiniteRegulator) (A : Insertion r.geometry.n)

theorem no_exceptional : exceptional r A = 0 := by
  funext U
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [OrderedIndex.exceptional,density,ha]
  · exact if_pos (four r U ha)

theorem no_bad : bad r A = 0 := by
  rw [bad,no_exceptional,Pi.zero_def,integral_zero,zero_div]

theorem density_invariant : density r (rotated A) = density r A := by
  funext U
  have e := exceptional_eq r A U
  rw [no_exceptional,Pi.zero_apply] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (by norm_num))).symm

theorem invariant : average r (rotated A) = average r A := by
  change (∫ U, density r (rotated A) U ∂linkMeasure r.geometry.n) / _ =
    (∫ U, density r A U ∂linkMeasure r.geometry.n) / _
  rw [density_invariant]

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) (w : Word)

theorem joint_rejection : joint R i N w = density (regulator tr i N) (rejected R i N w) := by
  rw [joint,no_exceptional,add_zero]

theorem no_remainder : remainder R i N w = 0 := no_bad _ _

theorem splice_only : residual R i N w = leakage R i N w := by
  rw [OrderedIndex.residual,no_remainder,add_zero]

end LatticeLinks

#print axioms LatticeLinks.no_exceptional
#print axioms LatticeLinks.no_bad
#print axioms LatticeLinks.density_invariant
#print axioms LatticeLinks.invariant
#print axioms LatticeLinks.joint_rejection
#print axioms LatticeLinks.no_remainder
#print axioms LatticeLinks.splice_only
