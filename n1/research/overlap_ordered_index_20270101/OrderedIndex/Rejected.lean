import OrderedIndex.Splice
import OrderedIndex.Filter

/-! Project only the comparison list. Every rejected slot has the exact coefficient difference, with all original means accounted for. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
namespace OrderedIndex

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)

def slot (p : Mark) := R.smear i N p.1 p.2

def rejected (w : Word) : Insertion (tr.size i N) :=
  splice (regulator tr i N) (slot R i N) (slot (projectMap R) i N) w

def leakage (w : Word) : ℂ := average (regulator tr i N) (rejected R i N w)

def residual (w : Word) : ℂ := leakage R i N w + remainder (projectMap R) i N w

theorem rejected_good (w : Word) : rejected R i N w ∈ Good (tr.size i N) :=
  splice_good _ (smear_regular R i N w) (smear_regular (projectMap R) i N w)

theorem leakage_eq (w : Word) :
    leakage R i N w =
      average (regulator tr i N) (product (regulator tr i N) (smearList R i N w)) -
      average (regulator tr i N) (product (regulator tr i N) (smearList (projectMap R) i N w)) :=
  splice_average _ (smear_regular R i N w) (smear_regular (projectMap R) i N w)

theorem leakage_of_aligned (h : Aligned R) (w : Word) : leakage R i N w = 0 := by
  rw [leakage_eq, (retraction R).mpr h, sub_self]

theorem projected_residual (w : Word) :
    residual (projectMap R) i N w = remainder (projectMap R) i N w := by
  rw [residual, leakage_of_aligned _ i N (aligned_project R), twice_project, zero_add]

end OrderedIndex

#print axioms OrderedIndex.rejected_good
#print axioms OrderedIndex.leakage_eq
#print axioms OrderedIndex.leakage_of_aligned
#print axioms OrderedIndex.projected_residual
