import ActualOldOrdinaryPaperProjectionGraphRange432
/-! The true Paper occupied graph is not just a range inclusion.
Every graph vector (a,X a) is fixed by literal P(f,fv); every empty
(-Y b,b) is killed. Same actual scalar normalization. This pays
the range/empty source required for original real Gram solve. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryPaperGraphFixed432(f:ℂ)(v:Fin 4→ℂ)
    (hf:f*(1+actualOldOrdinaryPaperDot432 v)=1)(a:Fin 2→ℂ):
    let P:=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i)
    let X:=actualOldOrdinaryPaperGraphX432 v
    P *ᵥ actualOldOrdinarySpinJoin432 a (X *ᵥ a)=actualOldOrdinarySpinJoin432 a (X *ᵥ a):=by
  dsimp
  let P:=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i)
  let X:=actualOldOrdinaryPaperGraphX432 v
  let Y:=actualOldOrdinaryPaperGraphY432 v
  let z:=actualOldOrdinarySpinJoin432 a (X *ᵥ a)
  have hb:=actualOldOrdinaryPaperBandGraphBlocks432 f v hf
  have hYX:Y*X=actualOldOrdinaryPaperDot432 v • (1:Matrix (Fin 2) (Fin 2) ℂ):=
    actualOldOrdinaryPaperGraphYX432 v
  have hp:actualOldOrdinarySpinPlusRead432 (P *ᵥ z)=a:=by
    rw [actualOldOrdinarySpinPlusMulVec432,hb.1,hb.2.2.1]
    change (f • (1:Matrix (Fin 2) (Fin 2) ℂ))*ᵥactualOldOrdinarySpinPlusRead432 z+
      (f • Y)*ᵥactualOldOrdinarySpinMinusRead432 z=a
    dsimp [z]
    rw [actualOldOrdinarySpinJoinPlus432,actualOldOrdinarySpinJoinMinus432]
    simp only [Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec]
    rw [Matrix.smul_mul,Matrix.smul_mulVec]
    change f • a + f • ((Y*X) *ᵥ a)=a
    rw [hYX,Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul]
    rw [←add_smul]
    have he:f+f*actualOldOrdinaryPaperDot432 v=1:=by linear_combination hf
    rw [he,one_smul]
  have hm:actualOldOrdinarySpinMinusRead432 (P *ᵥ z)=X *ᵥ a:=by
    have h:=actualOldOrdinaryPaperGraphRange432 f v hf z
    change actualOldOrdinarySpinMinusRead432 (P *ᵥ z)=X *ᵥ actualOldOrdinarySpinPlusRead432 (P *ᵥ z) at h
    rw [hp] at h
    exact h
  change P *ᵥ z=z
  rw [←actualOldOrdinarySpinJoinRead432 (P *ᵥ z),hp,hm]

theorem actualOldOrdinaryPaperGraphEmpty432(f:ℂ)(v:Fin 4→ℂ)
    (hf:f*(1+actualOldOrdinaryPaperDot432 v)=1)(b:Fin 2→ℂ):
    let P:=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i)
    let Y:=actualOldOrdinaryPaperGraphY432 v
    P *ᵥ actualOldOrdinarySpinJoin432 (-(Y *ᵥ b)) b=0:=by
  dsimp
  apply (actualOldOrdinaryPaperGraphKernel432 f v hf _).mpr
  rw [actualOldOrdinarySpinJoinPlus432,actualOldOrdinarySpinJoinMinus432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphFixed432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphEmpty432
