import ActualOldOrdinaryPaperGraphProjection432
/-! Actual old Paper chiral blocks: true occupied range and empty
kernel at a punctured real momentum or algebraically nonzero
f. Same original P, X,Y from actual variable band. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinarySpinPlusRead432(z:Fin 4→ℂ):Fin 2→ℂ:=
  fun i=>z (actualOldOrdinaryPlusSpin432 i)
def actualOldOrdinarySpinMinusRead432(z:Fin 4→ℂ):Fin 2→ℂ:=
  fun i=>z (actualOldOrdinaryMinusSpin432 i)

def actualOldOrdinarySpinJoin432(a b:Fin 2→ℂ):Fin 4→ℂ:=
  ![a 0,a 1,b 0,b 1]

theorem actualOldOrdinarySpinJoinPlus432(a b:Fin 2→ℂ):
    actualOldOrdinarySpinPlusRead432 (actualOldOrdinarySpinJoin432 a b)=a:=by
  funext i;fin_cases i <;> rfl

theorem actualOldOrdinarySpinJoinMinus432(a b:Fin 2→ℂ):
    actualOldOrdinarySpinMinusRead432 (actualOldOrdinarySpinJoin432 a b)=b:=by
  funext i;fin_cases i <;> rfl

theorem actualOldOrdinarySpinJoinRead432(z:Fin 4→ℂ):
    actualOldOrdinarySpinJoin432 (actualOldOrdinarySpinPlusRead432 z) (actualOldOrdinarySpinMinusRead432 z)=z:=by
  funext i;fin_cases i <;> rfl

theorem actualOldOrdinarySpinPlusMulVec432(P:Matrix (Fin 4) (Fin 4) ℂ)(z:Fin 4→ℂ):
    actualOldOrdinarySpinPlusRead432 (P *ᵥ z)=
      (P.submatrix actualOldOrdinaryPlusSpin432 actualOldOrdinaryPlusSpin432)*ᵥactualOldOrdinarySpinPlusRead432 z+
      (P.submatrix actualOldOrdinaryPlusSpin432 actualOldOrdinaryMinusSpin432)*ᵥactualOldOrdinarySpinMinusRead432 z:=by
  funext i
  simp [actualOldOrdinarySpinPlusRead432,actualOldOrdinarySpinMinusRead432,
    actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem actualOldOrdinarySpinMinusMulVec432(P:Matrix (Fin 4) (Fin 4) ℂ)(z:Fin 4→ℂ):
    actualOldOrdinarySpinMinusRead432 (P *ᵥ z)=
      (P.submatrix actualOldOrdinaryMinusSpin432 actualOldOrdinaryPlusSpin432)*ᵥactualOldOrdinarySpinPlusRead432 z+
      (P.submatrix actualOldOrdinaryMinusSpin432 actualOldOrdinaryMinusSpin432)*ᵥactualOldOrdinarySpinMinusRead432 z:=by
  funext i
  simp [actualOldOrdinarySpinPlusRead432,actualOldOrdinarySpinMinusRead432,
    actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem actualOldOrdinaryPaperGraphRange432(f:ℂ)(v:Fin 4→ℂ)
    (hf:f*(1+actualOldOrdinaryPaperDot432 v)=1)(z:Fin 4→ℂ):
    let P:=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i)
    let X:=actualOldOrdinaryPaperGraphX432 v
    actualOldOrdinarySpinMinusRead432 (P *ᵥ z)=
      X *ᵥ actualOldOrdinarySpinPlusRead432 (P *ᵥ z):=by
  dsimp
  have hb:=actualOldOrdinaryPaperBandGraphBlocks432 f v hf
  rw [actualOldOrdinarySpinMinusMulVec432,actualOldOrdinarySpinPlusMulVec432,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]
  simp [Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem actualOldOrdinaryPaperGraphKernel432(f:ℂ)(v:Fin 4→ℂ)
    (hf:f*(1+actualOldOrdinaryPaperDot432 v)=1)(z:Fin 4→ℂ):
    let P:=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i)
    let Y:=actualOldOrdinaryPaperGraphY432 v
    P *ᵥ z=0↔actualOldOrdinarySpinPlusRead432 z=-(Y *ᵥ actualOldOrdinarySpinMinusRead432 z):=by
  dsimp
  let P:=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i)
  let Y:=actualOldOrdinaryPaperGraphY432 v
  have hb:=actualOldOrdinaryPaperBandGraphBlocks432 f v hf
  have hf0:f≠0:=by intro h;rw [h,zero_mul] at hf;norm_num at hf
  have hp:actualOldOrdinarySpinPlusRead432 (P *ᵥ z)=
      f • (actualOldOrdinarySpinPlusRead432 z+Y *ᵥ actualOldOrdinarySpinMinusRead432 z):=by
    rw [actualOldOrdinarySpinPlusMulVec432,hb.1,hb.2.2.1]
    simp [Matrix.smul_mulVec,Matrix.one_mulVec,smul_add,Y]
  constructor
  · intro h
    change P *ᵥ z=0 at h
    rw [h] at hp
    change (0:Fin 2→ℂ)=_ at hp
    exact (eq_neg_iff_add_eq_zero).2 (smul_eq_zero.mp hp.symm |>.resolve_left hf0)
  · intro h
    change P *ᵥ z=0
    have hp0:actualOldOrdinarySpinPlusRead432 (P *ᵥ z)=0:=by
      rw [hp,h,neg_add_cancel,smul_zero]
    have hm0:actualOldOrdinarySpinMinusRead432 (P *ᵥ z)=0:=by
      rw [actualOldOrdinaryPaperGraphRange432 f v hf z,hp0,Matrix.mulVec_zero]
    rw [←actualOldOrdinarySpinJoinRead432 (P *ᵥ z),hp0,hm0]
    funext i;fin_cases i <;> rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinJoinRead432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinPlusMulVec432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinMinusMulVec432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphRange432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphKernel432
