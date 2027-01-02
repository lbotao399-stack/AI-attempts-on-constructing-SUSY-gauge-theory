import ActualOldOrdinaryGramL2Dot432
/-! Quantitative Gram lower from a genuine bounded right inverse
on occupied/empty ranges. The exact original Gram is
F P F† + G C G†. Dot products retain the true Hermitian projections;
no dimension/cardinal price or independently fitted inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix Complex
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 1800000
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K][DecidableEq I][DecidableEq J][DecidableEq K]

theorem actualOldOrdinaryGramProjectionDot432(P:Matrix J J ℂ)(F:Matrix I J ℂ)
    (hP:Pᴴ=P)(x:I→ℂ)(u:J→ℂ)(hu:P*ᵥ u=u):
    dotProduct (star x) (F*ᵥ u)=dotProduct (star (P*ᵥ(Fᴴ*ᵥ x))) u:=by
  calc
    _=dotProduct (star (Fᴴ*ᵥ x)) u:=actualOldOrdinaryGramL2DotAdjoint432 F x u
    _=dotProduct (star (Fᴴ*ᵥ x)) (P*ᵥ u):=by rw [hu]
    _=dotProduct (star (Pᴴ*ᵥ(Fᴴ*ᵥ x))) u:=actualOldOrdinaryGramL2DotAdjoint432 P _ u
    _=_:=by rw [hP]

theorem actualOldOrdinaryGramEnergyEq432(P:Matrix J J ℂ)(C:Matrix K K ℂ)
    (F:Matrix I J ℂ)(G:Matrix I K ℂ)
    (hP:Pᴴ=P)(hC:Cᴴ=C)(hP2:P*P=P)(hC2:C*C=C)(x:I→ℂ):
    let a:=P*ᵥ(Fᴴ*ᵥ x)
    let b:=C*ᵥ(Gᴴ*ᵥ x)
    dotProduct (star x) ((F*P*Fᴴ+G*C*Gᴴ)*ᵥ x)=
      ((actualOldOrdinaryGramL2Vec432 a)^2+(actualOldOrdinaryGramL2Vec432 b)^2:ℝ):=by
  let a:=P*ᵥ(Fᴴ*ᵥ x)
  let b:=C*ᵥ(Gᴴ*ᵥ x)
  have ha:P*ᵥ a=a:=by
    unfold a
    rw [Matrix.mulVec_mulVec,hP2]
  have hb:C*ᵥ b=b:=by
    unfold b
    rw [Matrix.mulVec_mulVec,hC2]
  change dotProduct (star x) ((F*P*Fᴴ+G*C*Gᴴ)*ᵥ x)=_
  have hF:(F*P*Fᴴ)*ᵥ x=F*ᵥ a:=by unfold a;rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have hG:(G*C*Gᴴ)*ᵥ x=G*ᵥ b:=by unfold b;rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  rw [Matrix.add_mulVec,hF,hG]
  rw [dotProduct_add,actualOldOrdinaryGramProjectionDot432 P F hP x a ha,
    actualOldOrdinaryGramProjectionDot432 C G hC x b hb,
    actualOldOrdinaryGramL2DotSelf432,actualOldOrdinaryGramL2DotSelf432]
  push_cast <;> rfl

theorem actualOldOrdinaryGramBoundedSurjectionFloor432(P:Matrix J J ℂ)(C:Matrix K K ℂ)
    (F:Matrix I J ℂ)(G:Matrix I K ℂ)
    (hP:Pᴴ=P)(hC:Cᴴ=C)(hP2:P*P=P)(hC2:C*C=C)
    (B:ℝ)(hB:0<B)
    (hSurj:∀x:I→ℂ,∃(u:J→ℂ)(v:K→ℂ),P*ᵥ u=u ∧ C*ᵥ v=v ∧
       F*ᵥ u+G*ᵥ v=x ∧ actualOldOrdinaryGramL2Vec432 u+actualOldOrdinaryGramL2Vec432 v≤B*actualOldOrdinaryGramL2Vec432 x)
    (x:I→ℂ):
    (actualOldOrdinaryGramL2Vec432 x/B)^2≤
      (dotProduct (star x) ((F*P*Fᴴ+G*C*Gᴴ)*ᵥ x)).re:=by
  let a:=P*ᵥ(Fᴴ*ᵥ x)
  let b:=C*ᵥ(Gᴴ*ᵥ x)
  let X:=actualOldOrdinaryGramL2Vec432 x
  let A:=actualOldOrdinaryGramL2Vec432 a
  let D:=actualOldOrdinaryGramL2Vec432 b
  let R:=Real.sqrt (A^2+D^2)
  have hA:0≤A:=actualOldOrdinaryGramL2VecNonneg432 _
  have hD:0≤D:=actualOldOrdinaryGramL2VecNonneg432 _
  have hX:0≤X:=actualOldOrdinaryGramL2VecNonneg432 _
  have hR:0≤R:=Real.sqrt_nonneg _
  have hR2:R^2=A^2+D^2:=Real.sq_sqrt (by positivity)
  have hAR:A≤R:=by nlinarith
  have hDR:D≤R:=by nlinarith
  obtain ⟨u,v,hu,hv,hEq,hNorm⟩:=hSurj x
  have he:dotProduct (star x) x=dotProduct (star a) u+dotProduct (star b) v:=by
    calc
      _=dotProduct (star x) (F*ᵥ u+G*ᵥ v):=by rw [hEq]
      _=_:=by rw [dotProduct_add,actualOldOrdinaryGramProjectionDot432 P F hP x u hu,
        actualOldOrdinaryGramProjectionDot432 C G hC x v hv]
  have hz:X^2≤R*(B*X):=by
    have hh:=congrArg (fun z:ℂ=>‖z‖) he
    rw [actualOldOrdinaryGramL2DotSelf432,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hh
    change X^2=‖dotProduct (star a) u+dotProduct (star b) v‖ at hh
    calc
      _≤‖dotProduct (star a) u‖+‖dotProduct (star b) v‖:=hh.le.trans (norm_add_le _ _)
      _≤A*actualOldOrdinaryGramL2Vec432 u+D*actualOldOrdinaryGramL2Vec432 v:=
        add_le_add (actualOldOrdinaryGramL2DotNorm432 a u) (actualOldOrdinaryGramL2DotNorm432 b v)
      _≤R*actualOldOrdinaryGramL2Vec432 u+R*actualOldOrdinaryGramL2Vec432 v:=
        add_le_add (mul_le_mul_of_nonneg_right hAR (actualOldOrdinaryGramL2VecNonneg432 _))
          (mul_le_mul_of_nonneg_right hDR (actualOldOrdinaryGramL2VecNonneg432 _))
      _=R*(actualOldOrdinaryGramL2Vec432 u+actualOldOrdinaryGramL2Vec432 v):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hNorm hR
  have hx:X≤R*B:=by
    by_cases h:X=0
    · rw [h];positivity
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hX (Ne.symm h))
      nlinarith only [hz]
  have hDiv:X/B≤R:=(div_le_iff₀ hB).2 hx
  rw [actualOldOrdinaryGramEnergyEq432 P C F G hP hC hP2 hC2]
  change (X/B)^2≤(((A^2+D^2:ℝ):ℂ)).re
  rw [Complex.ofReal_re,←hR2]
  exact pow_le_pow_left₀ (by positivity) hDiv 2
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramProjectionDot432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramEnergyEq432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramBoundedSurjectionFloor432
