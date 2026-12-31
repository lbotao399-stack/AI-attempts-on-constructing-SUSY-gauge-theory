import PairedWords.CutRule
import PairedWords.ExactNotes
import PairedWords.Original
import LatticeDag.Scalar

/-! Changing from the chosen scalar to the exact ordered mean subtracts the expectation of the original centered field. -/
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
variable (D : Notes tr) (i N : ℕ)

def fieldAt (p : Mark) := atMark D i N p.1 p.2

def excess (p : Mark) := wordO D.R D.z i N [p]

theorem field_good (p : Mark) :
    fieldAt D i N p ∈ Good (tr.size i N) :=
  (Good _).sub_mem (good_order (good_smear D.R i N p.1 p.2))
    (good_const (algebraMap ℂ (Obs (tr.size i N)) (D.z i N p.1 p.2)))

theorem excess_eq (p : Mark) :
    excess D i N p = meanO D.R i N p.1 p.2 - D.z i N p.1 p.2 := by
  have hA := good_order (good_smear D.R i N p.1 p.2)
  have e := expect_centred (β := tr.β i N) (m := 0)
    (denominatorA_nz tr i N) hA (D.z i N p.1 p.2)
  refine Eq.trans ?_ e
  simp only [excess,wordO,List.map_singleton,List.prod_singleton]
  congr 1
  funext U
  rw [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,Algebra.algebraMap_eq_smul_one]

theorem exact_field :
    fieldAt (exactNotes D) i N = subtract (fieldAt D i N) (excess D i N) := by
  funext p U
  simp only [subtract,fieldAt,atMark,exactNotes,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,
    excess_eq,sub_smul,Algebra.algebraMap_eq_smul_one]
  rw [sub_sub_sub_cancel_right]

theorem field_word (w : Word) :
    wordO D.R D.z i N w = expect (tr.β i N) 0 (w.map (fieldAt D i N)).prod := by
  unfold wordO
  congr 1
  funext U
  refine Eq.trans ?_ (map_list_prod (Pi.evalRingHom (fun _ => Obs (tr.size i N)) U)
    (w.map (fieldAt D i N))).symm
  rw [List.map_map]
  rfl

#print axioms PairedWords.fieldAt
#print axioms PairedWords.excess
#print axioms PairedWords.field_good
#print axioms PairedWords.excess_eq
#print axioms PairedWords.exact_field
#print axioms PairedWords.field_word

end PairedWords
end
