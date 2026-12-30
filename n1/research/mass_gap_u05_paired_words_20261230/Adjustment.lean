import PairedWords.Means
import PairedWords.LinkPlane

/-! The change in each scalar is evaluated after the actual shift to the link plane. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
open scoped ComplexConjugate
variable (D : Notes tr) (i N : ℕ) (μ : Fin 4)
open LatticeMove

abbrev ScalarMap := ℕ → ℕ → Label → Test → ℂ

def resetScalar (z : ScalarMap) : Notes tr := { D with z := z }

def liftField (p : Mark) := fieldAt D i N (shiftM (delta tr μ N) p)

def changeOn (z : ScalarMap) (p : Mark) :=
  let r := shiftM (delta tr μ N) p
  z i N r.1 r.2 - D.z i N r.1 r.2

theorem lift_good (p : Mark) :
    liftField D i N μ p ∈ Good (tr.size i N) :=
  field_good D i N _

theorem adjusted_field (z : ScalarMap) :
    liftField (resetScalar D z) i N μ =
      subtract (liftField D i N μ) (changeOn D i N μ z) := by
  funext p U
  simp only [liftField,subtract,fieldAt,atMark,resetScalar,changeOn,Pi.sub_apply,Pi.smul_apply,
    Pi.one_apply,sub_smul,Algebra.algebraMap_eq_smul_one]
  rw [sub_sub_sub_cancel_right]

theorem moved_excess (p : Mark) :
    changeOn D i N μ (meanO D.R) p = excess D i N (shiftM (delta tr μ N) p) :=
  (excess_eq D i N _).symm

#print axioms PairedWords.ScalarMap
#print axioms PairedWords.resetScalar
#print axioms PairedWords.liftField
#print axioms PairedWords.changeOn
#print axioms PairedWords.lift_good
#print axioms PairedWords.adjusted_field
#print axioms PairedWords.moved_excess

end PairedWords
end
