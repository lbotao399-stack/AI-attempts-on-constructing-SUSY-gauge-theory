import LatticeLinks.Words
import LatticeDag.SameLimit

/-! Quarter rotation of an arbitrary coefficient family. Each mean includes its own internal ordering. -/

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
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable (tr : Trajectory) (i N : ℕ)

def read (F : Fam) (f : GoT.Test) : Insertion (tr.size i N) :=
  OrderedIndex.center (regulator tr i N) (OneMap.smear tr i N F f)

theorem good_read (F : Fam) (f : GoT.Test) : read tr i N F f ∈ Compact.Good (tr.size i N) :=
  OrderedIndex.good_center (regulator tr i N) (OneMap.good_smear (tr := tr) i N F f)

theorem smear_turn (F : Fam) (f : GoT.Test) :
    OneMap.smear tr i N (familyQuarter F) f = rotated (OneMap.smear tr i N F f) := by
  funext U
  simp only [OneMap.smear, familyQuarter, LinearMap.coe_mk, AddHom.coe_mk,
    Finsupp.mapRange.linearMap_apply, rotated, map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [Finsupp.sum_mapRange_index (by intro a; simp)]
  simp only [Finsupp.sum, map_sum, map_smul, quarter_site, AlgHom.toLinearMap_apply]

theorem read_turn (F : Fam) (f : GoT.Test) :
    read tr i N (familyQuarter F) f = rotated (read tr i N F f) := by
  rw [read, smear_turn, center_change _ (OneMap.good_smear _ _ _ _),
    LatticeLinks.no_bad, mul_zero, zero_smul, add_zero]
  rfl

theorem read_smul (c : ℂ) (F : Fam) (f : GoT.Test) :
    read tr i N (c • F) f = c • read tr i N F f := by
  rw [read, OneMap.smear_smul, center_smul]
  rfl

theorem read_add (F G : Fam) (f : GoT.Test) :
    read tr i N (F + G) f = read tr i N F f + read tr i N G f := by
  unfold read OrderedIndex.center
  rw [OneMap.smear_add, average_add _ (OneMap.good_smear _ _ _ _) (OneMap.good_smear _ _ _ _),
    add_smul]
  exact add_sub_add_comm (OneMap.smear tr i N F f) (OneMap.smear tr i N G f) _ _

end NullTwist

#print axioms NullTwist.good_read
#print axioms NullTwist.smear_turn
#print axioms NullTwist.read_turn
#print axioms NullTwist.read_smul
#print axioms NullTwist.read_add
