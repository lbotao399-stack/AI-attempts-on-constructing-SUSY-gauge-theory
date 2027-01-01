import WeightTurn.Entries

/-! A genuine Majorana scalar at doubled weight six. Reversal of the order in the antilinear operation is retained. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open XuGap.ActualFiniteSU2OverlapU01

def density : Raw :=
  (singletRaw 0 1 - singletRaw 1 0) + (singletRaw 3 2 - singletRaw 2 3)

theorem density_mem : density ∈ polyDim 6 :=
  add_mem (sub_mem (singletRaw_mem 0 1) (singletRaw_mem 1 0))
    (sub_mem (singletRaw_mem 3 2) (singletRaw_mem 2 3))

theorem density_phase : rawQuarter density = -density := by
  simp only [density,map_add,map_sub,singletRaw,map_sum,rawQuarter_word,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,factorPhase,letterPhase]
  simp [spinPhase,show ¬(3:Fin 4).val < 2 by decide,show ¬(2:Fin 4).val < 2 by decide,
    Complex.I_mul_I,Finset.sum_neg_distrib]
  abel

theorem density_reflect (μ : Fin 4) : Symmetry.refl μ density = density := by
  simp only [density,singletRaw,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_add,map_sub,word_cons,word_nil,mul_one,
    refl_mul,refl_ι,reflFactor_gluino,Symmetry.sign,List.count_nil,pow_zero,phase,
    one_mul,one_smul,Fin.sum_univ_four,spin_table]
  fin_cases μ <;>
    simp [spinTable,GaussianInt.toComplex_def,smul_mul_smul_comm,Complex.I_mul_I,
      neg_mul,mul_neg,smul_smul] <;> abel

theorem density_par : par density = density := by
  rw [←raw_square,density_phase,map_neg,density_phase,neg_neg]

end WeightTurn

#print axioms WeightTurn.density_mem
#print axioms WeightTurn.density_phase
#print axioms WeightTurn.density_reflect
#print axioms WeightTurn.density_par
