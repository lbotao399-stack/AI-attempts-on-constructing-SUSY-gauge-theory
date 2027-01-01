import LatticeCharacter.Labels

/-! Squaring the lattice character gives the original parity before and after the classical quotient. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
namespace LatticeCharacter

theorem raw_square (P : Raw) : rawQuarter (rawQuarter P) = par P := by
  induction P using FreeAlgebra.induction with
  | grade0 z => simp only [AlgHom.commutes]
  | grade1 p =>
    rw [rawQuarter_gen,map_smul,rawQuarter_gen,smul_smul,par_ι]
    obtain ⟨⟨ds,a,b⟩ | ⟨ds,i⟩,c⟩ := p
    · simp [factorPhase,letterPhase,LatticeDag.Exchange.isGluino]
    · simp only [factorPhase,letterPhase,spinPhase]
      split_ifs <;> simp_all [LatticeDag.Exchange.isGluino,Complex.I_mul_I]
  | add P Q a b => simp only [map_add,a,b]
  | mul P Q a b => simp only [map_mul,a,b]

theorem square (V : Label) : lQuarter (lQuarter V) = lpar V := by
  obtain ⟨P,h⟩ := exists_raw V
  exact Subtype.ext (by rw [lQuarter_mk _ _ (lQuarter_mk V P h),raw_square,lpar_mk _ _ h])

end LatticeCharacter

#print axioms LatticeCharacter.raw_square
#print axioms LatticeCharacter.square
