import XuGap.ActualFiniteBerezinU01
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic.FinCases
set_option linter.unnecessarySeqFocus false
namespace XuGap.ActualU2PfaffianCongruence
noncomputable section
open scoped BigOperators Matrix
open Finset Function
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The product of the bilinear form on disjoint slots is genuinely multilinear. -/
def pairedMultilinear (r:ℕ) (B:V→ₗ[ℂ] V→ₗ[ℂ] ℂ) : MultilinearMap ℂ (fun _ : Fin r × Fin 2 => V) ℂ where
  toFun v := ∏ j : Fin r, B (v (j,0)) (v (j,1))
  map_update_add' v i x y := by
    classical
    have aux (z:V) : (∏ j : Fin r, B (Function.update v i z (j,0)) (Function.update v i z (j,1))) =
        B (Function.update v i z (i.1,0)) (Function.update v i z (i.1,1)) *
          ∏ j ∈ (univ : Finset (Fin r)).erase i.1, B (v (j,0)) (v (j,1)) := by
      rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i.1)]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne (by intro h; exact hji (congrArg Prod.fst h)),Function.update_of_ne (by intro h; exact hji (congrArg Prod.fst h))]
    rw [aux,aux,aux]
    rcases i with ⟨i,k⟩
    fin_cases k <;> simp [Function.update_apply,LinearMap.add_apply,add_mul]
  map_update_smul' v i c x := by
    classical
    have aux (z:V) : (∏ j : Fin r, B (Function.update v i z (j,0)) (Function.update v i z (j,1))) =
        B (Function.update v i z (i.1,0)) (Function.update v i z (i.1,1)) *
          ∏ j ∈ (univ : Finset (Fin r)).erase i.1, B (v (j,0)) (v (j,1)) := by
      rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i.1)]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne (by intro h; exact hji (congrArg Prod.fst h)),Function.update_of_ne (by intro h; exact hji (congrArg Prod.fst h))]
    rw [aux,aux]
    rcases i with ⟨i,k⟩
    fin_cases k <;> simp [Function.update_apply,LinearMap.smul_apply,smul_eq_mul,mul_assoc]

def pairedAlternating (r:ℕ) (B:V→ₗ[ℂ] V→ₗ[ℂ] ℂ) : V [⋀^Fin (r*2)]→ₗ[ℂ] ℂ :=
  ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹ •
    MultilinearMap.alternatization ((pairedMultilinear r B).domDomCongr finProdFinEquiv)

theorem pairedAlternating_apply (r:ℕ) (B:V→ₗ[ℂ] V→ₗ[ℂ] ℂ) (v:Fin (r*2)→V) :
    pairedAlternating r B v = ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹ *
      ∑ π : Equiv.Perm (Fin (r*2)), ((Equiv.Perm.sign π:ℤ):ℂ) *
        ∏ j : Fin r, B (v (π (finProdFinEquiv (j,0)))) (v (π (finProdFinEquiv (j,1)))) := by
  simp only [pairedAlternating,AlternatingMap.smul_apply,MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply,pairedMultilinear,MultilinearMap.coe_mk,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  simp [Units.smul_def,zsmul_eq_mul]

open XuGap.ActualFiniteSU2OverlapU01

theorem actual_pf_alternating (r:ℕ) (A:Matrix (Fin (r*2)) (Fin (r*2)) ℂ) :
    pfaffianOrdered (r*2) A = pairedAlternating r A.toBilin' (Pi.basisFun ℂ (Fin (r*2))) := by
  by_cases hr:r=0
  · subst r
    rw [pairedAlternating_apply]
    simp [pfaffianOrdered,orderedWord]
  · have hn:r*2≠0 := by omega
    rw [pairedAlternating_apply]
    unfold pfaffianOrdered orderedWord
    rw [dif_neg hn,if_pos (by omega : 0≤r*2 ∧ (r*2-0)%2=0)]
    simp only [Nat.sub_zero,show r*2/2=r by omega,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    -- all selected indices are strictly inside the physical ordered range
    simp only [Pi.basisFun_apply,Matrix.toBilin'_single]
    rw [div_eq_inv_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    congr 1
    apply Fintype.prod_equiv (finCongr (show r*2/2=r by omega))
    intro j
    have hj:j.val<r := by have := j.isLt; omega
    have h0 : 2*j.val<r*2 := by omega
    have h1 : 2*j.val+1<r*2 := by omega
    congr 2 <;> apply Fin.ext <;> simp [finProdFinEquiv,Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] <;> omega

theorem bilin_columns {I:Type*} [Fintype I] [DecidableEq I] (A T:Matrix I I ℂ) (j k:I) :
    A.toBilin' (fun i=>T i j) (fun i=>T i k)=(Tᵀ*A*T) j k := by
  simp only [Matrix.toBilin'_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem actual_ordered_pf_congr (r:ℕ) (A T:Matrix (Fin (r*2)) (Fin (r*2)) ℂ) :
    pfaffianOrdered (r*2) (Tᵀ*A*T)=T.det * pfaffianOrdered (r*2) A := by
  let v : Fin (r*2)→(Fin (r*2)→ℂ) := fun j i=>T i j
  have h : pairedAlternating r (Tᵀ*A*T).toBilin' (Pi.basisFun ℂ (Fin (r*2)))=
      pairedAlternating r A.toBilin' v := by
    rw [pairedAlternating_apply,pairedAlternating_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp [v,Pi.basisFun_apply,Matrix.toBilin'_single,bilin_columns]
  rw [actual_pf_alternating,h,actual_pf_alternating]
  let e := Pi.basisFun ℂ (Fin (r*2))
  let P := pairedAlternating r A.toBilin'
  change P v=T.det*P e
  have hv : e.toMatrix v = T := by
    ext i j
    change (Pi.basisFun ℂ (Fin (r*2))).repr (v j) i = T i j
    simp [v,Pi.basisFun_repr]
  have hh := congrArg (fun (f : (Fin (r*2)→ℂ) [⋀^Fin (r*2)]→ₗ[ℂ] ℂ)=>f v)
    (AlternatingMap.eq_smul_basis_det e P)
  change P v=P e*e.det v at hh
  rw [hh]
  change P e*(e.toMatrix v).det = _
  rw [hv,mul_comm]

#print axioms bilin_columns
#print axioms actual_ordered_pf_congr
#print axioms pairedMultilinear
#print axioms pairedAlternating
#print axioms pairedAlternating_apply
#print axioms actual_pf_alternating
end
end XuGap.ActualU2PfaffianCongruence
