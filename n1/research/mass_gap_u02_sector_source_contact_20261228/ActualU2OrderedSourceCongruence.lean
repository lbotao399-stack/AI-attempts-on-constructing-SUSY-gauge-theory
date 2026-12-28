import XuGap.ActualU2PfaffianCongruence
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.FinCases
set_option linter.unnecessarySeqFocus false
namespace XuGap.ActualU2OrderedSourceCongruence
noncomputable section
open scoped Matrix BigOperators TensorProduct
open ActualFiniteSU2OverlapU01 ActualU2PfaffianCongruence
variable {V:Type*} [AddCommGroup V] [Module ℂ V]

def linearProduct (k:ℕ) (f:Fin k→V→ₗ[ℂ] ℂ) : MultilinearMap ℂ (fun _:Fin k=>V) ℂ :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap f

def wordSlots (k r:ℕ) : Fin k ⊕ (Fin r × Fin 2) ≃ Fin (k+r*2) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def wordAlternating (k r:ℕ) (B:V→ₗ[ℂ] V→ₗ[ℂ] ℂ) (f:Fin k→V→ₗ[ℂ] ℂ) :
    V [⋀^Fin (k+r*2)]→ₗ[ℂ] ℂ :=
  ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹ • MultilinearMap.alternatization
    (((TensorProduct.lid ℂ ℂ).toLinearMap.compMultilinearMap
      ((linearProduct k f).domCoprod (pairedMultilinear r B))).domDomCongr (wordSlots k r))

theorem wordAlternating_apply (k r:ℕ) (B:V→ₗ[ℂ] V→ₗ[ℂ] ℂ)
    (f:Fin k→V→ₗ[ℂ] ℂ) (v:Fin (k+r*2)→V) :
    wordAlternating k r B f v = ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹ *
      ∑ π : Equiv.Perm (Fin (k+r*2)), ((Equiv.Perm.sign π:ℤ):ℂ) *
        ((∏ j : Fin k, f j (v (π (wordSlots k r (.inl j))))) *
          ∏ j : Fin r, B (v (π (wordSlots k r (.inr (j,0))))) (v (π (wordSlots k r (.inr (j,1)))))) := by
  simp only [wordAlternating,AlternatingMap.smul_apply,MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply,LinearMap.compMultilinearMap_apply,MultilinearMap.domCoprod_apply,
    LinearEquiv.coe_coe,TensorProduct.lid_tmul,linearProduct,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply,pairedMultilinear,MultilinearMap.coe_mk,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  simp [Units.smul_def,zsmul_eq_mul]

def rowLin {N:ℕ} (f:Fin N→ℂ) : (Fin N→ℂ)→ₗ[ℂ]ℂ where
  toFun v:=∑ i,f i*v i
  map_add' u v:=by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c v:=by simp [mul_left_comm,←Finset.mul_sum]

theorem rowLin_single {N:ℕ} (f:Fin N→ℂ) (i:Fin N) : rowLin f (Pi.single i 1)=f i := by
  simp [rowLin,Pi.single_apply,mul_ite]

theorem rowLin_columns {N:ℕ} (f:Fin N→ℂ) (T:Matrix (Fin N) (Fin N) ℂ) (j:Fin N) :
    rowLin f (fun i=>T i j)=(f ᵥ* T) j := rfl

theorem orderedWord_alternating (k r:ℕ) (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Fin (k+r*2)→ℂ) :
    orderedWord (k+r*2) k A f =
      wordAlternating k r A.toBilin' (fun j=>rowLin (f j)) (Pi.basisFun ℂ (Fin (k+r*2))) := by
  by_cases hN:k+r*2=0
  · have hk:k=0 := by omega
    have hr:r=0 := by omega
    subst k; subst r
    rw [wordAlternating_apply]
    simp [orderedWord]
  have hk : k≤k+r*2 := by omega
  have hr : ((k+r*2)-k)%2=0 := by omega
  rw [wordAlternating_apply]
  unfold orderedWord
  rw [dif_neg hN,if_pos ⟨hk,hr⟩]
  simp only [Pi.basisFun_apply,rowLin_single,Matrix.toBilin'_single]
  have hrr : (k+r*2-k)/2=r := by omega
  simp only [hrr]
  rw [div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [mul_assoc]
  apply congrArg (fun z => ((Equiv.Perm.sign π:ℤ):ℂ)*z)
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    have h1 : j.val<k+r*2 := j.isLt.trans_le hk
    congr 2
    apply Fin.ext
    simp [wordSlots,finSumFinEquiv,Nat.mod_eq_of_lt h1]
  · apply Fintype.prod_equiv (finCongr hrr)
    intro j
    have hj:j.val<r := by have:=j.isLt; omega
    have h0:k+2*j.val<k+r*2 := by omega
    have h1:k+2*j.val+1<k+r*2 := by omega
    congr 2 <;> apply Fin.ext <;> simp [wordSlots,finProdFinEquiv,finSumFinEquiv,Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] <;> omega

theorem actual_orderedWord_congr (k r:ℕ)
    (A T:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ) (f:Fin k→Fin (k+r*2)→ℂ) :
    orderedWord (k+r*2) k (Tᵀ*A*T) (fun j=>f j ᵥ* T)=T.det*orderedWord (k+r*2) k A f := by
  let v : Fin (k+r*2)→(Fin (k+r*2)→ℂ) := fun j i=>T i j
  have h : wordAlternating k r (Tᵀ*A*T).toBilin' (fun j=>rowLin (f j ᵥ* T)) (Pi.basisFun ℂ (Fin (k+r*2)))=
    wordAlternating k r A.toBilin' (fun j=>rowLin (f j)) v := by
    rw [wordAlternating_apply,wordAlternating_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    simp only [Pi.basisFun_apply,rowLin_single,Matrix.toBilin'_single, rowLin_columns,bilin_columns,v]
  rw [orderedWord_alternating,h,orderedWord_alternating]
  let e:=Pi.basisFun ℂ (Fin (k+r*2))
  let P:=wordAlternating k r A.toBilin' (fun j=>rowLin (f j))
  change P v=T.det*P e
  have hv:e.toMatrix v=T := by
    ext i j
    change (Pi.basisFun ℂ (Fin (k+r*2))).repr (v j) i=T i j
    simp [v,Pi.basisFun_repr]
  have hh:=congrArg (fun (F:(Fin (k+r*2)→ℂ) [⋀^Fin (k+r*2)]→ₗ[ℂ] ℂ)=>F v)
    (AlternatingMap.eq_smul_basis_det e P)
  change P v=P e*e.det v at hh
  rw [hh]
  change P e*(e.toMatrix v).det=_
  rw [hv,mul_comm]

#print axioms linearProduct
#print axioms wordSlots
#print axioms wordAlternating
#print axioms wordAlternating_apply
#print axioms rowLin
#print axioms rowLin_single
#print axioms rowLin_columns
#print axioms orderedWord_alternating
#print axioms actual_orderedWord_congr
end
end XuGap.ActualU2OrderedSourceCongruence
