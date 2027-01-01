import ActualFrameGradientChordAggregation432
import ActualOldOrderedFrameRouteCertificate432
import OriginalActualFrameFlatPairHessianCompleted851

/-! Original actual ordered pair reversal and mixed input incidence,
summed BEFORE absolute values. Exact factor two from ordered
endpoint reversal; no arbitrary stationary matrix. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

def actualFramePairInputMean432 (W:ActualFramePairRoutes n I J)
    (A:ActualFrameInput n):FrameVec I:=
  fun p=>(∑u:I,∑o:J,W.weight o*actualFramePairInputTangent432 W A p.1 u o p.2)/
    (Fintype.card I:ℝ)

theorem actualFramePairInputReverse432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n)(x u:I)(o:J)(c:Fin 3):
    actualFramePairInputTangent432 W A u x (C.reversePair o) c=
      -actualFramePairInputTangent432 W A x u o c:=by
  unfold actualFramePairInputTangent432
  rw [C.reversePaths,← C.pairEnds x u o,actualFrameFlatReverseSum432]
  ring

theorem actualFramePairInputOrderMeanReverse432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n)(x u:I)(c:Fin 3):
    (∑o:J,W.weight o*actualFramePairInputTangent432 W A u x o c)=
      -(∑o:J,W.weight o*actualFramePairInputTangent432 W A x u o c):=by
  calc
    _=∑o:J,W.weight (C.reversePair o)*
      actualFramePairInputTangent432 W A u x (C.reversePair o) c:=
        (C.reversePair.sum_comp _).symm
    _=_:=by
      simp_rw [C.weightReverse,actualFramePairInputReverse432 W C,mul_neg,
        Finset.sum_neg_distrib]

theorem actualFramePairInputMeanZero432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n)(c:Fin 3):
    ∑x:I,actualFramePairInputMean432 W A (x,c)=0:=by
  let m:=fun x u:I=>∑o:J,W.weight o*actualFramePairInputTangent432 W A x u o c
  have hanti:∀x u,m u x= -m x u:=fun x u=>actualFramePairInputOrderMeanReverse432 W C A x u c
  have h: (∑x:I,∑u:I,m x u)=0:=by
    have hneg:(∑x:I,∑u:I,m x u)= -(∑x:I,∑u:I,m x u):=by
      calc
        _=∑u:I,∑x:I,m x u:=Finset.sum_comm
        _=∑u:I,∑x:I,-m u x:=by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro x _
          exact hanti u x
        _=_:=by simp [Finset.sum_neg_distrib]
    linarith
  unfold actualFramePairInputMean432
  change (∑x:I,(∑u:I,m x u)/(Fintype.card I:ℝ))=0
  rw [←Finset.sum_div,h,zero_div]

/-- The exact endpoint incidence sum for antisymmetric ordered
pair values. The literal physical source above supplies d. -/
theorem actualOrderedAntisymmetricIncidence432
    (d:I→I→ℝ)(h:∀x u,d u x= -d x u)(p:I):
    (∑x:I,∑u:I,d x u*((if x=p then 1 else 0)-(if u=p then 1 else 0)))=
      2*(∑u:I,d p u):=by
  have hL:(∑x:I,∑u:I,d x u*(if x=p then 1 else 0))=∑u:I,d p u:=by
    calc
      _=∑x:I,if x=p then (∑u:I,d x u) else 0:=by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx:x=p <;> simp [hx]
      _=_:=by simp
  have hR:(∑x:I,∑u:I,d x u*(if u=p then 1 else 0))= -(∑u:I,d p u):=by
    rw [Finset.sum_comm]
    calc
      _=∑u:I,if u=p then (∑x:I,d x u) else 0:=by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu:u=p <;> simp [hu]
      _=∑x:I,d x p:=by simp
      _=∑x:I,-d p x:=by
        apply Finset.sum_congr rfl
        intro x _
        exact h p x
      _=_:=by simp [Finset.sum_neg_distrib]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [hL,hR]
  ring

/-- Substitution of the explicit original physical mean shows that
the first frame solution has root-fixed response equal to the
compiled original rooted frame: the preliminary parts cancel. -/
theorem actualFramePairInputMeanRootedResponse432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n)(root x:I)(c:Fin 3):
    -actualFramePairInputMean432 W A (x,c)+actualFramePairInputMean432 W A (root,c)+
      sumSigned (fun e=>A (e,c)) W.root (W.preliminary x)-
      sumSigned (fun e=>A (e,c)) W.root (W.preliminary root)=
      frameResponse W.site W.pair W.weight (fun e=>A (e,c)) x-
      frameResponse W.site W.pair W.weight (fun e=>A (e,c)) root:=by
  let s:=fun y:I=>sumSigned (fun e=>A (e,c)) W.root (W.preliminary y)
  have hmean (y:I):actualFramePairInputMean432 W A (y,c)=
      s y-frameResponse W.site W.pair W.weight (fun e=>A (e,c)) y-
        (∑u:I,s u)/(Fintype.card I:ℝ):=by
    unfold actualFramePairInputMean432 frameResponse
    simp_rw [actualFramePairInputTangent432, mul_sub,mul_add,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,←Finset.sum_mul,C.weightNormalized,one_mul,
      Finset.sum_const,nsmul_eq_mul]
    change _=_ 
    have hcard:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    field_simp [hcard]
    rw [Finset.card_univ]
    dsimp only [s]
    ring
  rw [hmean x,hmean root]
  dsimp [s]
  ring

theorem actualFrameZeroSignedSum432 (x:Site n)(p:List Step):
    sumSigned (0:Cochain n) x p=0:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>cases s <;> simp [sumSigned,stepVal,ih]

theorem actualFramePairZeroInputTangent432
    (W:ActualFramePairRoutes n I J)(x u:I)(o:J)(c:Fin 3):
    actualFramePairInputTangent432 W 0 x u o c=0:=by
  unfold actualFramePairInputTangent432
  change sumSigned (0:Cochain n) W.root (W.preliminary x)+
      sumSigned (0:Cochain n) (W.site x) (W.pair x u o)-
      sumSigned (0:Cochain n) W.root (W.preliminary u)=0
  rw [actualFrameZeroSignedSum432,actualFrameZeroSignedSum432,actualFrameZeroSignedSum432]
  ring

/-- Full original mixed form evaluated on one literal frame slot.
All ordered labels and both actual input/preliminary endpoints
are summed. The mean is the true uniform frame mean. -/
theorem actualFrameGradientMixedFormSlot432
    (W:ActualFramePairRoutes n I J)(C:ActualFrameRouteCertificate W)
    (A:ActualFrameInput n)(Z:FrameVec I)(p:FrameSlot I):
    actualFrameGradientMixedForm432 W A Z (Pi.single p 1)=
      (2/(Fintype.card I:ℝ))*(Z p-
        (∑x:I,Z (x,p.2))/(Fintype.card I:ℝ)+actualFramePairInputMean432 W A p):=by
  let d:=fun x u:I=>∑o:J,W.weight o*
    (Z (x,p.2)-Z (u,p.2)+actualFramePairInputTangent432 W A x u o p.2)
  have hd:∀x u,d u x= -d x u:=by
    intro x u
    dsimp [d]
    simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,C.weightNormalized,one_mul,
      actualFramePairInputOrderMeanReverse432 W C A x u p.2]
    ring
  have heval:∀x u:I,∀o:J,
      (∑c:Fin 3,actualFrameFullPairTangent432 W A Z x u o c*
        actualFrameFullPairTangent432 W 0 (Pi.single p 1) x u o c)=
      (Z (x,p.2)-Z (u,p.2)+actualFramePairInputTangent432 W A x u o p.2)*
        ((if x=p.1 then 1 else 0)-(if u=p.1 then 1 else 0)):=by
    intro x u o
    trans ∑c:Fin 3,if c=p.2 then
      (Z (x,p.2)-Z (u,p.2)+actualFramePairInputTangent432 W A x u o p.2)*
        ((if x=p.1 then 1 else 0)-(if u=p.1 then 1 else 0)) else 0
    · apply Finset.sum_congr rfl
      intro c _
      by_cases hc:c=p.2
      · subst c
        by_cases hx:x=p.1 <;> by_cases hu:u=p.1 <;>
          simp [actualFrameFullPairTangent432,actualFramePairZeroInputTangent432,
            Pi.single_apply,Prod.ext_iff,hx,hu] <;> ring
      · simp [actualFrameFullPairTangent432,actualFramePairZeroInputTangent432,
          Pi.single_apply,Prod.ext_iff,hc]
    · simp
  unfold actualFrameGradientMixedForm432
  simp_rw [heval]
  have hsplit:∀x u:I,
      (∑o:J,W.weight o*((Z (x,p.2)-Z (u,p.2)+
        actualFramePairInputTangent432 W A x u o p.2)*
        ((if x=p.1 then 1 else 0)-(if u=p.1 then 1 else 0))))=
      d x u*((if x=p.1 then 1 else 0)-(if u=p.1 then 1 else 0)):=by
    intro x u
    dsimp [d]
    simp_rw [←mul_assoc,←Finset.sum_mul]
  simp_rw [hsplit]
  rw [actualOrderedAntisymmetricIncidence432 d hd p.1]
  unfold actualFramePairInputMean432
  dsimp [d]
  simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,C.weightNormalized,one_mul,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have hp:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp [hp]
  rw [Finset.card_univ] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFramePairInputMeanZero432
#print axioms Step17Source.Occupied.HardTwo.actualOrderedAntisymmetricIncidence432
