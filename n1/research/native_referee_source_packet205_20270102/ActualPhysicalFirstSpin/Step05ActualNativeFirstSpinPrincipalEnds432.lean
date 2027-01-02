import Step05ActualNativeFirstSpinPrincipalInverse432

/-! Exact original first free particle and hole end at lifted zero.
Selected principal Gram inverse is used once, with all actual AF/AG and
P/H factors retained. No finite AP zero eigenvector is asserted. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
noncomputable section

theorem actualFirstAGMinusColumn432(s:ActualOrdinaryHistoryStep)
    (i:Fin 4)(hi : (2 : ℕ) ≤ i.val)(z:ActualOldOrdinaryCompression432 s.L) :
    actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) 0 z i =
      if z=actualFirstSpinMinusCompression432 s i hi then 1 else 0 := by
  classical
  cases z with
  | inl f =>
    have h:f.val.2≠i:=by
      intro he
      have hf:=f.property
      rw [he] at hf
      exact (Nat.not_lt.mpr hi) hf
    simp [actualFirstSpinMinusCompression432,actualOldOrdinaryVariableAGAlias432,h]
  | inr g =>
    simp [actualFirstSpinMinusCompression432,actualOldOrdinaryVariableAGAlias432,Subtype.ext_iff]

theorem actualFirstSpinParticleAliasOrigin432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)
    (hU:IsUnit (actualOldOrdinaryHistoryGramAlias432 s tail 0).det)
    (i:Fin 4)(q:ActualOldOrdinaryFineSpin432 s.L) :
    actualOldOrdinaryHistoryEpAlias432 s tail 0 i q =
      if (i.val < 2) ∧ q=actualFirstSpinSlot432 s i then (actualFirstSpinAmp432 s)⁻¹ else 0 := by
  classical
  let a:=actualFirstSpinAmp432 s
  let AF:=actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) 0
  let AG:=actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) 0
  let G:=actualOldOrdinaryHistoryGramAlias432 s tail 0
  let C:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) 0
  have ha:a≠0:=actualFirstSpinAmpNe432 s
  change (C*AGᵀ*G⁻¹*AF) i q=_
  by_cases hi:i.val<2
  · let p:=actualFirstSpinPlusCompression432 s i hi
    have hC(j):C i j=if j=i then 1 else 0:=by
      change ((1:Matrix (Fin 4) (Fin 4) ℂ)-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) 0) i j=_
      rw [actualFirstSpinCoarsePlus432]
      simp [hi]
    have hA(z):(C*AGᵀ) i z=if z=p then a else 0:=by
      rw [actualFirstSpinRowMulOne432 _ _ i i z 1 hC,one_mul,Matrix.transpose_apply]
      exact actualFirstAGPlusColumn432 s hm i hi z
    have hT(z):(C*AGᵀ*G⁻¹) i z=if z=p then a⁻¹ else 0:=by
      have hInv : G⁻¹ p z = if z=p then (a^2)⁻¹ else 0 := actualFirstSpinGramInversePlusRow432 s tail hm i hi hU z
      rw [actualFirstSpinRowMulOne432 _ _ i p z a hA,hInv]
      by_cases e:z=p
      · rw [if_pos e,if_pos e]
        field_simp [ha] <;> ring
      · simp [e]
    have hAF : AF p q = if q=actualFirstSpinSlot432 s i then 1 else 0 := actualFirstAFPlusRow432 s i hi q
    rw [actualFirstSpinRowMulOne432 _ _ i p q a⁻¹ hT,hAF]
    by_cases e:q=actualFirstSpinSlot432 s i <;> simp [hi,e,a]
  · have hC(j):C i j=0:=by
      change ((1:Matrix (Fin 4) (Fin 4) ℂ)-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) 0) i j=_
      rw [actualFirstSpinCoarsePlus432]
      simp [hi]
    have hA(z):(C*AGᵀ) i z=0:=by simp [Matrix.mul_apply,hC]
    have hT(z):(C*AGᵀ*G⁻¹) i z=0:=by simp [Matrix.mul_apply,hA]
    simp [Matrix.mul_apply,hT,hi]

theorem actualFirstSpinHoleAliasOrigin432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)
    (hU:IsUnit (actualOldOrdinaryHistoryGramAlias432 s tail 0).det)
    (q:ActualOldOrdinaryFineSpin432 s.L)(i:Fin 4) :
    actualOldOrdinaryHistoryEhAlias432 s tail 0 q i =
      if (2 ≤ i.val) ∧ q=actualFirstSpinSlot432 s i then (actualFirstSpinAmp432 s)⁻¹ else 0 := by
  classical
  let a:=actualFirstSpinAmp432 s
  let AF:=actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) 0
  let AG:=actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) 0
  let G:=actualOldOrdinaryHistoryGramAlias432 s tail 0
  let P:=actualOldOrdinaryHistoryFineBandAlias432 s tail 0
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) 0
  have ha:a≠0:=actualFirstSpinAmpNe432 s
  change (P*AFᵀ*G⁻¹*AG*H) q i=_
  simp only [Matrix.mul_assoc]
  by_cases hi : (2 : ℕ) ≤ i.val
  · let p:=actualFirstSpinMinusCompression432 s i hi
    let b:=actualFirstSpinSlot432 s i
    have hH(j):H j i=if j=i then 1 else 0:=by
      rw [show H j i=if i=j ∧ (2 ≤ j.val) then 1 else 0 from actualFirstSpinCoarseMinus432 s tail j i]
      by_cases e:j=i
      · subst j; simp [hi]
      · simp [e,Ne.symm e]
    have hA(z):(AG*H) z i=if z=p then 1 else 0:=by
      rw [actualFirstSpinColMulOne432 _ _ z i i 1 hH,mul_one]
      exact actualFirstAGMinusColumn432 s i hi z
    have hT(z):(G⁻¹*(AG*H)) z i=if z=p then (a^2)⁻¹ else 0:=by
      rw [actualFirstSpinColMulOne432 _ _ z p i 1 hA,mul_one]
      exact actualFirstSpinGramInverseMinusColumn432 s tail hm i hi hU z
    have hF(z):(AFᵀ*(G⁻¹*(AG*H))) z i=if z=b then a⁻¹ else 0:=by
      have hAF : AF p z = if z=b then a else 0 := actualFirstAFMinusRow432 s hm i hi z
      rw [actualFirstSpinColMulOne432 _ _ z p i (a^2)⁻¹ hT,Matrix.transpose_apply,hAF]
      by_cases e:z=b
      · rw [if_pos e,if_pos e]
        field_simp [ha] <;> ring
      · simp [e]
    rw [actualFirstSpinColMulOne432 _ _ q b i a⁻¹ hF]
    have hPc : P q b = if q=b ∧ (2 ≤ i.val) then 1 else 0 := actualFirstSpinFinePrincipalCol432 s tail i q
    rw [hPc]
    by_cases e:q=b <;> simp [e,b,actualFirstSpinSlot432,hi,a]
  · have hH(j):H j i=0:=by
      rw [show H j i=if i=j ∧ (2 ≤ j.val) then 1 else 0 from actualFirstSpinCoarseMinus432 s tail j i]
      by_cases e:j=i
      · subst j; simp [hi]
      · simp [Ne.symm e]
    have hA(z):(AG*H) z i=0:=by simp [Matrix.mul_apply,hH]
    have hT(z):(G⁻¹*(AG*H)) z i=0:=by simp [Matrix.mul_apply,hA]
    have hF(z):(AFᵀ*(G⁻¹*(AG*H))) z i=0:=by simp [Matrix.mul_apply,hT]
    simp [Matrix.mul_apply,hF,hi]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstSpinParticleAliasOrigin432
#print axioms Step17Source.Occupied.Marked.actualFirstSpinHoleAliasOrigin432
