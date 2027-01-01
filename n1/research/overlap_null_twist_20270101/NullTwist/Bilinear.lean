import LatticeGap.Checks.Bilinear
import LatticeDag.TwistedReal
import OrderedIndex.Coefficients
import NullTwist.Quotient

/-! A gauge singlet in the kernel of every exterior reading. Its two orders are distinct words before exterior evaluation. -/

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

def invisible : Raw := singletRaw 0 2 + singletRaw 2 0

theorem invisible_dim : invisible ∈ polyDim 6 :=
  add_mem (singletRaw_mem 0 2) (singletRaw_mem 2 0)

theorem invisible_quarter : rawQuarter invisible = invisible := by
  simp only [invisible,singletRaw,map_add,map_sum,rawQuarter_word,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,factorPhase,letterPhase]
  norm_num [spinPhase,Complex.I_mul_I]

theorem leading :
    coeff [(.gluino [] 0,0),(.gluino [] 2,0)] invisible = 1 := by
  simp only [invisible,singletRaw,Fin.sum_univ_three,OneMap.coeff_add,coeff_word]
  norm_num [show (2:Fin 3) ≠ 0 by decide, show (2:Fin 4) ≠ 0 by decide]

theorem invisible_ne : invisible ≠ 0 := by
  intro h
  have p := leading
  rw [h] at p
  simp [coeff] at p

theorem pair_value {a b : Fin 4} {n : ℕ} [NeZero n] (d : ℝ) (U : Config n) (x : Site n) (m : Fin 3) :
    polyAt d U x (LatticeGap.word [(.gluino [] a,m),(.gluino [] b,m)]) =
      (((d ^ (-(3:ℝ)/2) : ℝ) : ℂ) * (d ^ (-(3:ℝ)/2) : ℝ)) •
      (FreeAlgebra.ι ℂ (x,a,m) * FreeAlgebra.ι ℂ (x,b,m)) := by
  simp [LatticeGap.word,polyAt,factorAt,spinDiffs,LatticeDag.Xi.row_one,
    Letter.weight,smul_mul_smul_comm]
  rw [mul_smul]
  simp

theorem at_site {n : ℕ} [NeZero n] (d : ℝ) (U : Config n) (x : Site n) :
    exterior n (polyAt d U x invisible) = 0 := by
  simp only [invisible,singletRaw,map_add,map_sum,pair_value,map_smul,map_mul,exterior_letter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro m _
  rw [← smul_add]
  exact (congrArg _ (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) _ _)).trans (smul_zero _)

end NullTwist

#print axioms NullTwist.invisible_dim
#print axioms NullTwist.invisible_quarter
#print axioms NullTwist.leading
#print axioms NullTwist.invisible_ne
#print axioms NullTwist.pair_value
#print axioms NullTwist.at_site
