import WeightTurn.Block
import LatticeDag.Split.Charges.List

/-! The product of two original colour singlets. All four slots are undifferentiated gluinos. Repetition of the first and third spin label is deliberate. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

def leftA (a : Fin 3) : Factor := (.gluino [] 0,a)
def leftB (a : Fin 3) : Factor := (.gluino [] 1,a)
def rightA (a : Fin 3) : Factor := (.gluino [] 2,a)
def singlet : Raw := ∑ a, word [leftA a,leftB a]
def testSix : Raw := (∑ a, word [leftA a,rightA a]) * singlet

theorem test_expands : testSix =
    ∑ a, ∑ b, word [leftA a,rightA a,leftA b,leftB b] := by
  rw [testSix,singlet,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ =>
    (word_append [leftA a,rightA a] [leftA b,leftB b]).symm

theorem test_dim : testSix ∈ polyDim 12 := by
  constructor
  · rw [test_expands]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    exact Submodule.subset_span ⟨[leftA a,rightA a,leftA b,leftB b],by simp,le_rfl,rfl⟩
  · intro u
    simp only [testSix,singlet,word_cons,word_nil,mul_one,map_mul,leftA,leftB,rightA,
      LatticeDag.NameList.turn_pair]

theorem survives : coeffL [leftA 0,leftB 0] singlet = 1 := by
  simp only [singlet,map_sum,show ∀ l, coeffL [leftA 0,leftB 0] (word l) =
    if l = [leftA 0,leftB 0] then 1 else 0 from coeff_word _]
  simp [leftA,leftB]

end ColumnTwist

#print axioms ColumnTwist.test_expands
#print axioms ColumnTwist.test_dim
#print axioms ColumnTwist.survives
