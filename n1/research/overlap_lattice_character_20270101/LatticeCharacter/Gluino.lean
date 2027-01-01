import LatticeCharacter.Inversion

/-! The degree-three letters see the two planes as a chiral sign. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
open LatticeDag LatticeDag.OneMap Recon.Quarter
namespace LatticeCharacter

theorem invert_gluino (i : Fin 4) (c : Fin 3) :
    Complex.I • inversion (FreeAlgebra.ι ℂ (.gluino [] i,c)) =
      rawQuarter (FreeAlgebra.ι ℂ (.gluino [] i,c)) := by
  have e : FreeAlgebra.ι ℂ ((.gluino [] i,c) : Factor) =
      ∑ j, (Pi.single i 1 : Fin 4 → ℂ) j • FreeAlgebra.ι ℂ ((.gluino [] j,c) : Factor) := by
    simp [Pi.single_apply]
  rw [rawQuarter_gen]
  conv_lhs => rw [e]
  simp only [inversion,AlgHom.comp_apply,quarter_gluino,map_smul,List.map_nil,
    sign,List.count_nil,pow_zero,one_smul,Matrix.vecMul_vecMul]
  rw [Matrix.mul_assoc (spinT 1 0 * spinT 1 0),spin_product]
  fin_cases i <;> simp [Matrix.vecMul,dotProduct,gradingSpin,Fin.sum_univ_four,
    Pi.single_apply,factorPhase,letterPhase,spinPhase]

end LatticeCharacter

#print axioms LatticeCharacter.invert_gluino
