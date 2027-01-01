import LatticeCharacter.ColourOdd

/-! The two actual half turns on a differentiated letter. The sign of every direction of the ordered derivative list is retained. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

theorem curvature (ds : List (Fin 4)) (a b : Fin 4) (c : Fin 3) :
    inversion (FreeAlgebra.ι ℂ (.curv ds a b,c)) =
    (-1 : ℂ)^ds.length • FreeAlgebra.ι ℂ (.curv ds a b,c) := by
  simp only [inversion,AlgHom.comp_apply,quarter_curv,map_smul,smul_smul]
  rw [← mul_assoc,sign_all,List.length_cons,List.length_cons,pow_succ,pow_succ]
  simp

theorem spinor (ds : List (Fin 4)) (i : Fin 4) (c : Fin 3) :
    Complex.I • inversion (FreeAlgebra.ι ℂ (.gluino ds i,c)) =
    (-1 : ℂ)^ds.length • rawQuarter (FreeAlgebra.ι ℂ (.gluino ds i,c)) := by
  have e : FreeAlgebra.ι ℂ ((.gluino ds i,c) : Factor) =
      ∑ j, (Pi.single i 1 : Fin 4 → ℂ) j • FreeAlgebra.ι ℂ ((.gluino ds j,c) : Factor) := by
    simp [Pi.single_apply]
  rw [rawQuarter_gen]
  conv_lhs => rw [e]
  simp only [inversion,AlgHom.comp_apply,quarter_gluino,map_smul,map_swap_swap,
    sign_swap,Matrix.vecMul_vecMul,smul_smul]
  rw [sign_all, Matrix.mul_assoc (spinT 1 0 * spinT 1 0),spin_product]
  rw [mul_comm Complex.I, mul_smul, mul_smul]
  congr 1
  fin_cases i <;> simp [Matrix.vecMul,dotProduct,XuGap.ActualFiniteSU2OverlapU01.gradingSpin,Fin.sum_univ_four,
    Pi.single_apply,factorPhase,letterPhase,spinPhase]

end WeightTurn

#print axioms WeightTurn.curvature
#print axioms WeightTurn.spinor
