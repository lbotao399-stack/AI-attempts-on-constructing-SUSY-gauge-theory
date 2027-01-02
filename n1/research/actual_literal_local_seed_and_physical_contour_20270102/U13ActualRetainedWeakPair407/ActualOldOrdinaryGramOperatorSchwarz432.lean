import ActualOldOrdinaryGramSparseL2Operator432
import ActualOldOrdinaryBandStripSchwarz432
/-! Scalarize the genuine finite Gram operator with two vectors,
then use actual scalar strip Schwarz. No matrix dimension factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000
theorem actualOldOrdinaryGramOperatorSchwarz432{I:Type*}[Fintype I][DecidableEq I]
    (A:HistMomentum→Matrix I I ℂ)(w M:ℝ)(hw:0<w)(hM:0≤M)
    (hA:∀i j,DifferentiableOn ℂ (fun p=>A p i j) (actualHistoryComplexBox432 w))
    (hU:∀p∈actualHistoryComplexBox432 w,‖A p‖≤M)
    (x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi)(z:HistMomentum)
    (hz:‖z-actualHistoryRealEmbed432 x‖<w):
    ‖A z-A (actualHistoryRealEmbed432 x)‖≤(2*M/w)*‖z-actualHistoryRealEmbed432 x‖:=by
  let c:=actualHistoryRealEmbed432 x
  let D:=A z-A c
  let C:ℝ:=(2*M/w)*‖z-c‖
  have hC:0≤C:=by dsimp [C];positivity
  change ‖D‖≤C
  apply actualOldOrdinaryGramOperatorFromVec432 D C hC
  intro v
  let u:=D*ᵥ v
  let F:=fun p=>dotProduct (star u) (A p*ᵥ v)
  let B:=M*actualOldOrdinaryGramL2Vec432 u*actualOldOrdinaryGramL2Vec432 v
  have hB0:0≤B:=by
    exact mul_nonneg (mul_nonneg hM (actualOldOrdinaryGramL2VecNonneg432 u)) (actualOldOrdinaryGramL2VecNonneg432 v)
  have hF:DifferentiableOn ℂ F (actualHistoryComplexBox432 w):=by
    unfold F dotProduct Matrix.mulVec
    apply DifferentiableOn.fun_sum
    intro i _
    apply DifferentiableOn.mul (differentiableOn_const ((star u) i))
    apply DifferentiableOn.fun_sum
    intro j _
    exact (hA i j).mul (differentiableOn_const (v j))
  have hB(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):‖F p‖≤B:=by
    calc
      _≤actualOldOrdinaryGramL2Vec432 u*actualOldOrdinaryGramL2Vec432 (A p*ᵥ v):=actualOldOrdinaryGramL2DotNorm432 _ _
      _≤actualOldOrdinaryGramL2Vec432 u*(M*actualOldOrdinaryGramL2Vec432 v):=
        mul_le_mul_of_nonneg_left ((actualOldOrdinaryGramL2MulVec432 _ _).trans
          (mul_le_mul_of_nonneg_right (hU p hp) (actualOldOrdinaryGramL2VecNonneg432 v))) (actualOldOrdinaryGramL2VecNonneg432 u)
      _=B:=by dsimp [B];ring
  have h:=actualOldOrdinaryBandStripSchwarz432 F w B hw hB0 hF hB x hx z hz
  have he:F z-F c=dotProduct (star u) u:=by
    dsimp [F,u] -- retain D read
    rw [←dotProduct_sub,←Matrix.sub_mulVec]
  change ‖F z-F c‖≤(2*B/w)*‖z-c‖ at h
  rw [he,actualOldOrdinaryGramL2DotSelf432,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h
  have hsq:actualOldOrdinaryGramL2Vec432 u^2≤(C*actualOldOrdinaryGramL2Vec432 v)*actualOldOrdinaryGramL2Vec432 u:=by
    apply h.trans_eq
    dsimp [B,C]
    ring
  change actualOldOrdinaryGramL2Vec432 u≤C*actualOldOrdinaryGramL2Vec432 v
  by_cases hu:actualOldOrdinaryGramL2Vec432 u=0
  · rw [hu];exact mul_nonneg hC (actualOldOrdinaryGramL2VecNonneg432 v)
  · have hp:0<actualOldOrdinaryGramL2Vec432 u:=lt_of_le_of_ne (actualOldOrdinaryGramL2VecNonneg432 u) (Ne.symm hu)
    by_contra! hh
    have hm:=mul_lt_mul_of_pos_right hh hp
    nlinarith [hm,hsq]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramOperatorSchwarz432
