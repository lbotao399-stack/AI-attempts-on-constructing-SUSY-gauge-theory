import Paper.Pfaffian
import Mathlib.Analysis.Matrix.Order

/-! Actual paired-height quaternionic Gram Pfaffian, with literal author
paired order and positive CFC root. This re-proves the relevant old U02
Gram identity in 4.32 without pretending old 4.19 APIs. -/
namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix Equiv
noncomputable section
variable {r:ℕ}
abbrev PIndex (r:ℕ):=Fin r×Bool
abbrev QMat (r:ℕ):=Matrix (PIndex r) (PIndex r) ℂ

def Jstd (r:ℕ):QMat r:=Paper.pairing (Equiv.refl (PIndex r))

theorem actualJ_square : Jstd r*Jstd r= -(1:QMat r):=by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases b <;> cases d
  all_goals simp [Jstd,Paper.pairing,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  all_goals first | rfl | split_ifs; simp_all
  all_goals simp

theorem actualJ_transpose : (Jstd r)ᵀ= -Jstd r:=by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h:a=c
  · subst c
    cases b <;> cases d <;> simp [Jstd,Paper.pairing]
  · cases b <;> cases d <;> simp [Jstd,Paper.pairing,h,Ne.symm h]

theorem actualJ_real : (Jstd r).map star=Jstd r:=by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases b <;> cases d <;> by_cases h:a=c <;> simp [Jstd,Paper.pairing,h]

theorem actualJ_adjoint : (Jstd r)ᴴ= -Jstd r:=by
  change ((Jstd r).map star)ᵀ=_
  rw [actualJ_real,actualJ_transpose]

theorem actualJ_unitary_left : (Jstd r)ᴴ*Jstd r=1:=by
  rw [actualJ_adjoint,neg_mul,actualJ_square,neg_neg]

theorem actualJ_unitary_right : Jstd r*(Jstd r)ᴴ=1:=by
  rw [actualJ_adjoint,mul_neg,actualJ_square,neg_neg]

def qTransform (A:QMat r):QMat r:=Jstd r*A.map star*(Jstd r)ᴴ
theorem actualQ_mul (A B:QMat r):qTransform (A*B)=qTransform A*qTransform B:=by
  unfold qTransform
  have hm:(A*B).map star=A.map star*B.map star := by
    exact Matrix.map_mul (L:=A) (M:=B) (f:=starRingEnd ℂ)
  rw [hm]
  calc
    _=Jstd r*A.map star*((Jstd r)ᴴ*Jstd r)*B.map star*(Jstd r)ᴴ:=by rw [actualJ_unitary_left,mul_one];noncomm_ring
    _=_:=by noncomm_ring

theorem actualQ_star (A:QMat r):qTransform Aᴴ=(qTransform A)ᴴ:=by
  unfold qTransform
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have h:(Aᴴ).map star=(A.map star)ᴴ:=by ext i j;simp
  rw [h]
  exact mul_assoc _ _ _

theorem actualQ_psd (A:QMat r)(h:A.PosSemidef):(qTransform A).PosSemidef:=by
  unfold qTransform
  have ha:A.map star=Aᵀ:=by
    calc
      _=(Aᴴ)ᵀ:=rfl
      _=Aᵀ:=by rw [h.isHermitian]
  rw [ha]
  exact h.transpose.mul_mul_conjTranspose_same (Jstd r)

theorem actualQ_relation (A:QMat r)(h:qTransform A=A):A*Jstd r=Jstd r*A.map star:=by
  calc
    _=qTransform A*Jstd r:=by rw [h]
    _=_:=by unfold qTransform;rw [mul_assoc _ (Jstd r)ᴴ (Jstd r),actualJ_unitary_left,mul_one]

theorem actualQ_sqrt (A:QMat r)(h:A.PosSemidef)(hq:qTransform A=A):
    qTransform (CFC.sqrt A)=CFC.sqrt A:=by
  have hs:(CFC.sqrt A).PosSemidef:=(CFC.sqrt_nonneg A).posSemidef
  have hqps:0≤qTransform (CFC.sqrt A):=(actualQ_psd _ hs).nonneg
  symm
  apply (CFC.sqrt_eq_iff A (qTransform (CFC.sqrt A)) h.nonneg hqps).2
  rw [←actualQ_mul,←pow_two,CFC.sq_sqrt A,hq]

def pairedPf (A:QMat r):ℂ:=
  Paper.pfaffian (Equiv.refl (PIndex r)) A /
    Paper.pfaffian (Equiv.refl (PIndex r)) (Jstd r)

theorem actualPairedPf_J : pairedPf (Jstd r)=1:=by
  unfold pairedPf Jstd
  exact div_self (Paper.pfaffian_pairing _)

theorem actualPairedPf_congr (A T:QMat r):pairedPf (Tᵀ*A*T)=T.det*pairedPf A:=by
  unfold pairedPf
  rw [Paper.pfaffian_congr,mul_div_assoc]

theorem actualHermitianPairedGramRoot (G:QMat r)(h:G.PosSemidef)(hq:qTransform G=G):
    pairedPf (G*Jstd r)=(CFC.sqrt G).det:=by
  let S:=CFC.sqrt G
  have hS:S.PosSemidef:=(CFC.sqrt_nonneg G).posSemidef
  have hSq:qTransform S=S:=actualQ_sqrt G h hq
  have hSS:S*S=G:=by simpa [S,pow_two] using CFC.sq_sqrt G
  have hs:S.map star=Sᵀ:=by
    calc
      _=(Sᴴ)ᵀ:=rfl
      _=Sᵀ:=by rw [hS.isHermitian]
  have hrel:S*Jstd r=Jstd r*Sᵀ:=by
    rw [←hs]
    exact actualQ_relation S hSq
  have he:S*Jstd r*Sᵀ=G*Jstd r:=by rw [mul_assoc,←hrel,←mul_assoc,hSS]
  have hh:=actualPairedPf_congr (Jstd r) Sᵀ
  rw [Matrix.transpose_transpose,he,Matrix.det_transpose,actualPairedPf_J,mul_one] at hh
  exact hh

theorem actualHermitianPairedGramNonneg (G:QMat r)(h:G.PosSemidef)(hq:qTransform G=G):
    0≤pairedPf (G*Jstd r):=by
  rw [actualHermitianPairedGramRoot G h hq]
  exact ((CFC.sqrt_nonneg G).posSemidef).det_nonneg

theorem actualHermitianPairedGramSquare (G:QMat r)(h:G.PosSemidef)(hq:qTransform G=G):
    pairedPf (G*Jstd r)^2=G.det:=by
  rw [actualHermitianPairedGramRoot G h hq,pow_two,←Matrix.det_mul,←pow_two,CFC.sq_sqrt G]

theorem actualQ_map_involutive (A:QMat r):(A.map star).map star=A:=by
  ext i j
  exact star_star _

theorem actualQuaternionUnitarySymplectic (A:QMat r)(h:qTransform A=A)(hu:Aᴴ*A=1):
    Aᵀ*Jstd r*A=Jstd r:=by
  have hh:=congrArg (fun B:QMat r=>B.map (starRingEnd ℂ)) (actualQ_relation A h)
  simp only [Matrix.map_mul] at hh
  change A.map star*(Jstd r).map star=(Jstd r).map star*(A.map star).map star at hh
  rw [actualJ_real,actualQ_map_involutive] at hh
  have hbar:=congrArg (fun B:QMat r=>B.map (starRingEnd ℂ)) hu
  simp only [Matrix.map_mul] at hbar
  have ht:(Aᴴ).map (starRingEnd ℂ)=Aᵀ:=by ext i j;simp
  have ho:((1:QMat r).map (starRingEnd ℂ))=1:=by ext i j;simp [Matrix.one_apply]
  rw [ht,ho] at hbar
  change Aᵀ*A.map star=1 at hbar
  calc
    _=Aᵀ*(Jstd r*A):=mul_assoc _ _ _
    _=Aᵀ*(A.map star*Jstd r):=by rw [hh]
    _=(Aᵀ*A.map star)*Jstd r:=by rw [mul_assoc]
    _=Jstd r:=by rw [hbar,one_mul]

theorem actualQuaternionUnitaryDet (A:QMat r)(h:qTransform A=A)(hu:Aᴴ*A=1):
    A.det=1:=by
  have hh:=actualPairedPf_congr (Jstd r) A
  rw [actualQuaternionUnitarySymplectic A h hu,actualPairedPf_J,mul_one] at hh
  exact hh.symm

theorem actualQuaternionDetNonneg (A:QMat r)(h:qTransform A=A):0≤A.det:=by
  by_cases hz:A.det=0
  · rw [hz]
  · let G:=Aᴴ*A
    have hG:G.PosSemidef:=Matrix.posSemidef_conjTranspose_mul_self A
    let S:=CFC.sqrt G
    have hS:S.PosSemidef:=(CFC.sqrt_nonneg G).posSemidef
    have hSS:S*S=G:=by simpa [S,pow_two] using CFC.sq_sqrt G
    have hGq:qTransform G=G:=by
      unfold G
      rw [actualQ_mul,actualQ_star,h]
    have hSq:qTransform S=S:=actualQ_sqrt G hG hGq
    have hGdet:G.det≠0:=by
      unfold G
      rw [Matrix.det_mul,Matrix.det_conjTranspose]
      exact mul_ne_zero (star_ne_zero.mpr hz) hz
    have hSd:S.det≠0:=by
      intro hzero
      apply hGdet
      rw [←hSS,Matrix.det_mul,hzero,zero_mul]
    have hSu:IsUnit S.det:=hSd.isUnit
    let U:=A*S⁻¹
    have hUS:U*S=A:=by
      unfold U
      rw [mul_assoc,Matrix.nonsing_inv_mul S hSu,mul_one]
    have hUq:qTransform U=U:=by
      have hh:=congrArg qTransform hUS
      rw [actualQ_mul,hSq,h] at hh
      have he:qTransform U*S=U*S:=hh.trans hUS.symm
      have hzz:=congrArg (fun B:QMat r=>B*S⁻¹) he
      simpa only [mul_assoc,Matrix.mul_nonsing_inv S hSu,mul_one] using hzz
    have hUu:Uᴴ*U=1:=by
      have hh:=congrArg (fun B:QMat r=>Bᴴ*B) hUS
      change (U*S)ᴴ*(U*S)=G at hh
      rw [Matrix.conjTranspose_mul,hS.isHermitian,←hSS] at hh
      have he:S*(Uᴴ*U)*S=S*S:=by
        calc
          _=(S*Uᴴ)*(U*S):=by noncomm_ring
          _=_:=hh
      have hzz:=congrArg (fun B:QMat r=>S⁻¹*B*S⁻¹) he
      calc
        Uᴴ*U=(S⁻¹*S)*(Uᴴ*U)*(S*S⁻¹):=by rw [Matrix.nonsing_inv_mul S hSu,Matrix.mul_nonsing_inv S hSu,one_mul,mul_one]
        _=S⁻¹*(S*(Uᴴ*U)*S)*S⁻¹:=by noncomm_ring
        _=S⁻¹*(S*S)*S⁻¹:=hzz
        _=1:=by rw [←mul_assoc S⁻¹ S S,Matrix.nonsing_inv_mul S hSu,one_mul,Matrix.mul_nonsing_inv S hSu]
    have hd:U.det=1:=actualQuaternionUnitaryDet U hUq hUu
    rw [←hUS,Matrix.det_mul,hd,one_mul]
    exact hS.det_nonneg

theorem actualPairedCompleteMinor (A:QMat r)(hA:qTransform A=A):
    pairedPf ((Aᴴ*A)*Jstd r)=A.det:=by
  have hG:(Aᴴ*A).PosSemidef:=Matrix.posSemidef_conjTranspose_mul_self A
  have hGq:qTransform (Aᴴ*A)=Aᴴ*A:=by rw [actualQ_mul,actualQ_star,hA]
  have h0:=actualHermitianPairedGramNonneg _ hG hGq
  have h1:=actualQuaternionDetNonneg A hA
  have hs:=actualHermitianPairedGramSquare _ hG hGq
  rw [Matrix.det_mul,Matrix.det_conjTranspose] at hs
  have hr:star A.det=A.det:=by
    have hh:=Complex.nonneg_iff.mp h1
    apply Complex.ext <;> simp [hh.2.symm]
  rw [hr,←pow_two] at hs
  have he:=sq_eq_sq_iff_eq_or_eq_neg.mp hs
  rcases he with he|he
  · exact he
  · have hz:pairedPf ((Aᴴ*A)*Jstd r)=0:=le_antisymm (he ▸ neg_nonpos.mpr h1) h0
    rw [hz] at he⊢
    exact (neg_eq_zero.mp he.symm).symm

end
end OriginalActualPairedGram432
#print axioms OriginalActualPairedGram432.actualJ_square
#print axioms OriginalActualPairedGram432.actualJ_transpose
#print axioms OriginalActualPairedGram432.actualJ_real
#print axioms OriginalActualPairedGram432.actualJ_adjoint
#print axioms OriginalActualPairedGram432.actualJ_unitary_left
#print axioms OriginalActualPairedGram432.actualJ_unitary_right
#print axioms OriginalActualPairedGram432.actualQ_mul
#print axioms OriginalActualPairedGram432.actualQ_star
#print axioms OriginalActualPairedGram432.actualQ_psd
#print axioms OriginalActualPairedGram432.actualQ_relation
#print axioms OriginalActualPairedGram432.actualQ_sqrt
#print axioms OriginalActualPairedGram432.actualPairedPf_J
#print axioms OriginalActualPairedGram432.actualPairedPf_congr
#print axioms OriginalActualPairedGram432.actualHermitianPairedGramRoot
#print axioms OriginalActualPairedGram432.actualHermitianPairedGramNonneg
#print axioms OriginalActualPairedGram432.actualHermitianPairedGramSquare

#print axioms OriginalActualPairedGram432.actualQ_map_involutive
#print axioms OriginalActualPairedGram432.actualQuaternionUnitarySymplectic
#print axioms OriginalActualPairedGram432.actualQuaternionUnitaryDet
#print axioms OriginalActualPairedGram432.actualQuaternionDetNonneg
#print axioms OriginalActualPairedGram432.actualPairedCompleteMinor
