import ActualOldOrderedWordMixedAlternating432

/-! Actual finite orderedWord, all k source rows and r
matrix pairs, is the mixed alternating form evaluated on
true ordered basis. The exact source row right multiplication
and matrix congruence then follow by determinant. Source-only. -/
namespace XuGap.ActualOldOrderedWordMixed432
noncomputable section
open scoped BigOperators Matrix
open ActualFiniteSU2OverlapU01 ActualU2PfaffianCongruence

def sourceLinear432 {N k:ℕ}(f:Fin k→Fin N→ℂ)(j:Fin k):
    (Fin N→ℂ)→ₗ[ℂ] ℂ where
  toFun v:=∑i:Fin N,f j i*v i
  map_add' v w:=by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v:=by simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,mul_left_comm]

def sourceRightMul432 {N k:ℕ}(f:Fin k→Fin N→ℂ)(T:Matrix (Fin N) (Fin N) ℂ):
    Fin k→Fin N→ℂ:=fun j i=>∑a:Fin N,f j a*T a i

theorem sourceLinearBasis432 {N k:ℕ}(f:Fin k→Fin N→ℂ)(j:Fin k)(i:Fin N):
    sourceLinear432 f j (Pi.basisFun ℂ (Fin N) i)=f j i:=by
  classical
  simp [sourceLinear432,Pi.basisFun_apply,Pi.single_apply,Finset.sum_ite_eq']

theorem sourceLinearColumns432 {N k:ℕ}(f:Fin k→Fin N→ℂ)
    (T:Matrix (Fin N) (Fin N) ℂ)(j:Fin k)(i:Fin N):
    sourceLinear432 f j (fun a=>T a i)=sourceRightMul432 f T j i:=rfl

theorem actualOrderedWordMixedAlternating432(k r:ℕ)
    (A:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Fin (k+r*2)→ℂ):
    orderedWord (k+r*2) k A f=
      mixedAlternating432 k r (sourceLinear432 f) A.toBilin'
        (Pi.basisFun ℂ (Fin (k+r*2))):=by
  classical
  by_cases hz:k+r*2=0
  · have hk:k=0:=by omega
    have hr:r=0:=by omega
    subst k
    subst r
    simp [orderedWord,mixedAlternatingApply432]
  · rw [mixedAlternatingApply432]
    unfold orderedWord
    rw [dif_neg hz,if_pos (by omega:k≤k+r*2∧(k+r*2-k)%2=0)]
    simp only [show (k+r*2-k)/2=r by omega,
      sourceLinearBasis432,Pi.basisFun_apply,Matrix.toBilin'_single]
    rw [div_eq_inv_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    congr 1
    · apply Finset.prod_congr rfl
      intro j _
      congr 2
      apply Fin.ext
      have hj:j.val<k+r*2:=by have:=j.isLt;omega
      simp [mixedSlotEquiv432,finSumFinEquiv,Nat.mod_eq_of_lt hj]
    · apply Finset.prod_congr rfl
      intro j _
      have h0:k+2*j.val<k+r*2:=by have:=j.isLt;omega
      have h1:k+2*j.val+1<k+r*2:=by have:=j.isLt;omega
      congr 2 <;> apply Fin.ext <;>
        simp [mixedSlotEquiv432,finSumFinEquiv,finProdFinEquiv,Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] <;> omega

theorem actualOrderedWordCongruenceValid432(k r:ℕ)
    (A T:Matrix (Fin (k+r*2)) (Fin (k+r*2)) ℂ)
    (f:Fin k→Fin (k+r*2)→ℂ):
    orderedWord (k+r*2) k (Tᵀ*A*T) (sourceRightMul432 f T)=
      T.det*orderedWord (k+r*2) k A f:=by
  classical
  let v:Fin (k+r*2)→(Fin (k+r*2)→ℂ):=fun j i=>T i j
  let e:=Pi.basisFun ℂ (Fin (k+r*2))
  let P:=mixedAlternating432 k r (sourceLinear432 f) A.toBilin'
  have he:mixedAlternating432 k r (sourceLinear432 (sourceRightMul432 f T))
      (Tᵀ*A*T).toBilin' e=P v:=by
    rw [mixedAlternatingApply432]
    unfold P
    rw [mixedAlternatingApply432]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    simp only [e,sourceLinearBasis432,sourceLinearColumns432,v,
      Pi.basisFun_apply,Matrix.toBilin'_single,bilin_columns]
  rw [actualOrderedWordMixedAlternating432,he,actualOrderedWordMixedAlternating432]
  change P v=T.det*P e
  have hv:e.toMatrix v=T:=by
    ext i j
    change (Pi.basisFun ℂ (Fin (k+r*2))).repr (v j) i=T i j
    simp [v,Pi.basisFun_repr]
  have hh:=congrArg (fun (F:(Fin (k+r*2)→ℂ) [⋀^Fin (k+r*2)]→ₗ[ℂ] ℂ)=>F v)
    (AlternatingMap.eq_smul_basis_det e P)
  change P v=P e*e.det v at hh
  rw [hh]
  change P e*(e.toMatrix v).det=_
  rw [hv,mul_comm]

theorem actualOrderedWordCongruence432(N k:ℕ)
    (A T:Matrix (Fin N) (Fin N) ℂ)(f:Fin k→Fin N→ℂ):
    orderedWord N k (Tᵀ*A*T) (sourceRightMul432 f T)=T.det*orderedWord N k A f:=by
  by_cases hz:N=0
  · subst N
    by_cases hk:k=0
    · subst k
      simp [orderedWord,Matrix.det_fin_zero]
    · simp [orderedWord,hk]
  by_cases h:k≤N∧(N-k)%2=0
  · have he:N=k+(N-k)/2*2:=by omega
    obtain ⟨r,hr⟩:∃r:ℕ,N=k+r*2:=⟨(N-k)/2,he⟩
    subst N
    exact actualOrderedWordCongruenceValid432 k r A T f
  · simp [orderedWord,hz,h]

end
end XuGap.ActualOldOrderedWordMixed432
