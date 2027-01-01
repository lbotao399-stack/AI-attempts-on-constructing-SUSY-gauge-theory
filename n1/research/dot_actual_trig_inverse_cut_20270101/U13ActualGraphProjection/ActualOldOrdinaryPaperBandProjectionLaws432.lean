import ActualOldOrdinaryPaperGraphProjection432
/-! True actual Paper P on punctured graph, factored through
two-dimensional chiral graph embedding E and row read B=[I,Y].
P=f E B, BE=(1+v.v)I; hence idempotent. For real f,v same
actual Y=X†, P selfadjoint. No alternative fitted projector. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryPaperGraphEmbed432(X:Matrix (Fin 2) (Fin 2) ℂ):Matrix (Fin 4) (Fin 2) ℂ:=
  fun i j=>if h:i.val<2 then (1:Matrix (Fin 2) (Fin 2) ℂ) ⟨i.val,h⟩ j
    else X ⟨i.val-2,by omega⟩ j

def actualOldOrdinaryPaperGraphRead432(Y:Matrix (Fin 2) (Fin 2) ℂ):Matrix (Fin 2) (Fin 4) ℂ:=
  fun i j=>if h:j.val<2 then (1:Matrix (Fin 2) (Fin 2) ℂ) i ⟨j.val,h⟩
    else Y i ⟨j.val-2,by omega⟩

theorem actualOldOrdinaryPaperGraphReadEmbed432(X Y:Matrix (Fin 2) (Fin 2) ℂ):
    actualOldOrdinaryPaperGraphRead432 Y*actualOldOrdinaryPaperGraphEmbed432 X=1+Y*X:=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPaperGraphEmbed432,
      Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] <;> ring

theorem actualOldOrdinaryPaperGraphEmbedAdjoint432(X:Matrix (Fin 2) (Fin 2) ℂ):
    (actualOldOrdinaryPaperGraphEmbed432 X)ᴴ=actualOldOrdinaryPaperGraphRead432 Xᴴ:=by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPaperGraphEmbed432,
      Matrix.one_apply]

theorem actualOldOrdinaryPaperGraphProjectionFactor432(f:ℂ)(v:Fin 4→ℂ)
    (hf:f*(1+actualOldOrdinaryPaperDot432 v)=1):
    actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i)=
      f • (actualOldOrdinaryPaperGraphEmbed432 (actualOldOrdinaryPaperGraphX432 v)*
        actualOldOrdinaryPaperGraphRead432 (actualOldOrdinaryPaperGraphY432 v)):=by
  have hb:=actualOldOrdinaryPaperBandGraphBlocks432 f v hf
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.1 (0:Fin 2)) (0:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.1 (0:Fin 2)) (1:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.2.1 (0:Fin 2)) (0:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.2.1 (0:Fin 2)) (1:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.1 (1:Fin 2)) (0:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.1 (1:Fin 2)) (1:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.2.1 (1:Fin 2)) (0:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.2.1 (1:Fin 2)) (1:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.1 (0:Fin 2)) (0:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.1 (0:Fin 2)) (1:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.2.2 (0:Fin 2)) (0:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.2.2 (0:Fin 2)) (1:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.1 (1:Fin 2)) (0:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.1 (1:Fin 2)) (1:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.2.2 (1:Fin 2)) (0:Fin 2))
    | simpa [actualOldOrdinaryPaperGraphEmbed432,actualOldOrdinaryPaperGraphRead432,actualOldOrdinaryPlusSpin432,actualOldOrdinaryMinusSpin432,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using (congrFun (congrFun hb.2.2.2 (1:Fin 2)) (1:Fin 2))

theorem actualOldOrdinaryPaperBandProjectionIdempotent432(f:ℂ)(v:Fin 4→ℂ)
    (hf:f*(1+actualOldOrdinaryPaperDot432 v)=1):
    let P:=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i)
    P*P=P:=by
  dsimp
  rw [actualOldOrdinaryPaperGraphProjectionFactor432 f v hf]
  let E:=actualOldOrdinaryPaperGraphEmbed432 (actualOldOrdinaryPaperGraphX432 v)
  let B:=actualOldOrdinaryPaperGraphRead432 (actualOldOrdinaryPaperGraphY432 v)
  have he:B*E=(1+actualOldOrdinaryPaperDot432 v) • (1:Matrix (Fin 2) (Fin 2) ℂ):=by
    dsimp [B,E]
    rw [actualOldOrdinaryPaperGraphReadEmbed432,actualOldOrdinaryPaperGraphYX432,add_smul,one_smul]
  change (f • (E*B))*(f • (E*B))=f • (E*B)
  have hprod:(E*B)*(E*B)=E*(B*E)*B:=by simp [Matrix.mul_assoc]
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hprod,he]
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,smul_smul]
  rw [mul_assoc,hf,mul_one]

theorem actualOldOrdinaryPaperBandProjectionHermitian432(f:ℂ)(v:Fin 4→ℂ)
    (hf:f*(1+actualOldOrdinaryPaperDot432 v)=1)(hfr:star f=f)(hv:∀i,star (v i)=v i):
    let P:=actualOldOrdinaryPaperBandProjection432 f (fun i=>f*v i)
    Pᴴ=P:=by
  dsimp
  rw [actualOldOrdinaryPaperGraphProjectionFactor432 f v hf]
  simp only [←actualOldOrdinaryPaperGraphAdjoint432 v hv,←actualOldOrdinaryPaperGraphEmbedAdjoint432,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hfr]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphReadEmbed432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphProjectionFactor432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperBandProjectionIdempotent432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperBandProjectionHermitian432
