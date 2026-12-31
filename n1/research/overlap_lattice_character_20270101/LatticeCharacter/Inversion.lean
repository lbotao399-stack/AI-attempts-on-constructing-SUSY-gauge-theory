import LatticeCharacter.Spin
import LatticeCharacter.Parity
import Recon.Stmt.QuarterMap

/-! The two disjoint half-turns act by the grading matrix on a covariant gluino, with the full derivative sign. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
open LatticeDag LatticeDag.OneMap Recon.Quarter
namespace LatticeCharacter

def inversion : Raw →ₐ[ℂ] Raw :=
  (quarter 3 2).comp ((quarter 3 2).comp ((quarter 1 0).comp (quarter 1 0)))

theorem spin_product :
    (spinT 1 0 * spinT 1 0) * (spinT 3 2 * spinT 3 2) = gradingSpin := by
  rw [spinT_sq (by decide),spinT_sq (by decide),neg_mul_neg]
  have a : gammaSpin 0 * gammaSpin 1 =
      Matrix.diagonal ![Complex.I,-Complex.I,Complex.I,-Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_four,gammaSpin,Matrix.diagonal_apply]
  have b : gammaSpin 2 * gammaSpin 3 =
      Matrix.diagonal ![-Complex.I,Complex.I,Complex.I,-Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_four,gammaSpin,Matrix.diagonal_apply]
  rw [a,b,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gradingSpin,Matrix.diagonal_apply,Complex.I_mul_I]

theorem sign_all (ds : List (Fin 4)) :
    sign 0 ds * sign 1 ds * sign 2 ds * sign 3 ds = (-1 : ℂ)^ds.length := by
  induction ds with
  | nil => simp [sign]
  | cons i ds ih =>
    simp only [sign_cons,List.length_cons,pow_succ,← ih]
    fin_cases i <;> simp +decide [dirSign]

theorem invert_curv (a b : Fin 4) (c : Fin 3) :
    inversion (FreeAlgebra.ι ℂ (.curv [] a b,c)) = FreeAlgebra.ι ℂ (.curv [] a b,c) := by
  simp only [inversion,AlgHom.comp_apply,quarter_curv,map_smul,smul_smul]
  rw [← mul_assoc,sign_all]
  simp

end LatticeCharacter

#print axioms LatticeCharacter.spin_product
#print axioms LatticeCharacter.sign_all
#print axioms LatticeCharacter.invert_curv
