import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Literal closed homogeneous polynomial two-form and its
radial potential, original Fields(1). The actual finite color
coordinate can be fixed independently; all four axes remain. -/
noncomputable section
open scoped BigOperators
namespace WeightTurn
open MvPolynomial
abbrev JetPoly432:=MvPolynomial (Fin 4) ℂ

def actualOldClosedJetPotential432 (r:ℕ)(B:Fin 4→Fin 4→JetPoly432)(μ:Fin 4):JetPoly432:=
  ((r+2:ℂ)⁻¹) • ∑ρ:Fin 4,(X ρ:JetPoly432)*B ρ μ

theorem actualOldClosedJetProductDerivative432(B:Fin 4→Fin 4→JetPoly432)(μ ν:Fin 4):
    pderiv μ (∑ρ:Fin 4,(X ρ:JetPoly432)*B ρ ν)=
      B μ ν+∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv μ (B ρ ν):=by
  rw [map_sum]
  simp only [pderiv_mul,Finset.sum_add_distrib,pderiv_X,Pi.single_apply]
  have h0:(∑i:Fin 4,(if i=μ then (1:JetPoly432) else 0)*B i ν)=B μ ν:=by
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [h0]

theorem actualOldClosedJetPotentialCurvature432(r:ℕ)(B:Fin 4→Fin 4→JetPoly432)
    (hAnti:∀μ ν,B ν μ= -(B μ ν))
    (hClose:∀μ ν ρ,pderiv μ (B ρ ν)-pderiv ν (B ρ μ)=pderiv ρ (B μ ν))
    (hHom:∀μ ν,(B μ ν).IsHomogeneous r)(μ ν:Fin 4):
    pderiv μ (actualOldClosedJetPotential432 r B ν)-pderiv ν (actualOldClosedJetPotential432 r B μ)=B μ ν:=by
  simp only [actualOldClosedJetPotential432,(pderiv _).map_smul,←smul_sub,
    actualOldClosedJetProductDerivative432]
  have he:(∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv μ (B ρ ν))-
      (∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv ν (B ρ μ))=
      ∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv ρ (B μ ν):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←mul_sub,hClose]
  rw [hAnti μ ν]
  have hh: B μ ν+(∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv μ (B ρ ν))-
      (-B μ ν+(∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv ν (B ρ μ)))=
      (r+2:ℂ) • B μ ν:=by
    rw [show B μ ν+(∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv μ (B ρ ν))-
      (-B μ ν+(∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv ν (B ρ μ)))=
      B μ ν+B μ ν+((∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv μ (B ρ ν))-
      (∑ρ:Fin 4,(X ρ:JetPoly432)*pderiv ν (B ρ μ))) by abel,he,(hHom μ ν).sum_X_mul_pderiv]
    rw [add_smul,Nat.cast_smul_eq_nsmul,two_smul]
    abel
  have hNZ:(r+2:ℂ)≠0:=by exact_mod_cast (show r+2≠0 by omega)
  rw [hh,smul_smul,inv_mul_cancel₀ hNZ,one_smul]

theorem actualOldClosedJetPotentialRadial432(r:ℕ)(B:Fin 4→Fin 4→JetPoly432)
    (hAnti:∀μ ν,B ν μ= -(B μ ν)):
    ∑μ:Fin 4,(X μ:JetPoly432)*actualOldClosedJetPotential432 r B μ=0:=by
  let T:JetPoly432:=∑μ:Fin 4,∑ρ:Fin 4,(X μ:JetPoly432)*X ρ*B ρ μ
  have ht:T= -T:=by
    calc
      T = ∑ρ:Fin 4,∑μ:Fin 4,(X μ:JetPoly432)*X ρ*B ρ μ := by
        dsimp [T]
        exact Finset.sum_comm
      _ = -T := by
        dsimp [T]
        simp only [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro μ _
        apply Finset.sum_congr rfl
        intro ρ _
        rw [hAnti ρ μ]
        ring
  have hz:T=0:=by
    have hh:(2:JetPoly432)*T=0:=by linear_combination ht
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  unfold actualOldClosedJetPotential432
  simp_rw [mul_smul_comm,←Finset.smul_sum,Finset.mul_sum,←mul_assoc]
  change ((r+2:ℂ)⁻¹) • T=0
  rw [hz,smul_zero]

end WeightTurn
#print axioms WeightTurn.actualOldClosedJetProductDerivative432
#print axioms WeightTurn.actualOldClosedJetPotentialCurvature432
#print axioms WeightTurn.actualOldClosedJetPotentialRadial432
