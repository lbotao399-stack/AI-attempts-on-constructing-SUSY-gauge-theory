import ColumnTwist.Triplet
import ColumnTwist.Triple
import ColumnTwist.Colour

/-! A nonempty test of the regular minus raw correction. Both original colour contractions are taken before comparing the two outputs. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable {C : Factor → Factor → ℂ} {z : ℂ}

structure OnTest (C : Factor → Factor → ℂ) (z : ℂ) : Prop where
  parity : Parity C
  aa : ∀ a b, C (leftA a) (leftA b) = 0
  ab : ∀ a b, C (leftA a) (leftB b) = 0
  qb : ∀ a b, C (rightA a) (leftB b) = 0
  first : ∀ a, C (leftA a) (rightA a) = z
  middle : ∀ a b, C (rightA a) (leftA b) = if a = b then -z else 0

theorem at_test (e : OnTest C z) (a b : Fin 3) :
    start C false (word [leftA a,rightA a,leftA b,leftB b]) =
      word [leftA a,rightA a,leftA b,leftB b] -
      ((if a = b then -z else 0) • word [leftA a,leftB b] +
       z • word [leftA b,leftB b]) := by
  rw [four_odd e.parity _ _ _ _ (e.aa a b) (e.ab a b) (e.ab b b) (e.qb a b),
    e.middle,e.first,sub_sub]

theorem factor_two (e : OnTest C z) :
    start C false testSix = testSix - (2*z) • singlet := by
  rw [test_expands,map_sum]
  simp_rw [map_sum,at_test e]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,ite_smul,zero_smul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,← Finset.smul_sum]
  rw [singlet]
  congr 1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  module

end ColumnTwist

#print axioms ColumnTwist.at_test
#print axioms ColumnTwist.factor_two
