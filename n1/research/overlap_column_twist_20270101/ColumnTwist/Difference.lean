import ColumnTwist.Probe
import ColumnTwist.Gauge

/-! A wrong contraction leaves a nonempty gauge singlet of physical dimension three when the input has dimension six. The difference survives omission of the fully contracted words. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

def tested (z : ℂ) := start (copies (probePair z)) false testSix

theorem test_formula (z : ℂ) : tested z = testSix - (2*z) • singlet :=
  factor_two (probe_test z)

theorem test_gauge (z : ℂ) : tested z ∈ polyDim 12 :=
  gauge (probe_test z).parity (invariant_copies _) test_dim

theorem singlet_grade : singlet ∈ polyDim 6 := by
  constructor
  · refine Submodule.sum_mem _ fun a _ => ?_
    exact Submodule.subset_span ⟨[leftA a,leftB a],by simp,le_rfl,rfl⟩
  · intro u
    simp only [singlet,word_cons,word_nil,mul_one,leftA,leftB,LatticeDag.NameList.turn_pair]

theorem difference : tested probeRaw - tested probeReg = -singlet := by
  rw [test_formula,test_formula,probe_values.1,probe_values.2]
  module

theorem detected :
    coeffL [leftA 0,leftB 0] (tested probeRaw - tested probeReg) = -1 := by
  rw [difference,map_neg,survives]

theorem different : tested probeRaw ≠ tested probeReg := by
  intro h
  have e := detected
  rw [h,sub_self,map_zero] at e
  norm_num at e

end ColumnTwist

#print axioms ColumnTwist.test_formula
#print axioms ColumnTwist.test_gauge
#print axioms ColumnTwist.singlet_grade
#print axioms ColumnTwist.difference
#print axioms ColumnTwist.detected
#print axioms ColumnTwist.different
