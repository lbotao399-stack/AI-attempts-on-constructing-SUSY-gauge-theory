import ActualOldNativeFirstW1CorrectorCoarsePurePrice432
import ActualOldNativeFirstW1CommonPureGaugeCap432
import ActualOldNativeBareCappedPowerGaugeBlock432
import ActualOldNativeFiberPureColor432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairedGaugeFrame851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]

theorem actualOldNativeGaugeTransport432(g:Site n→SU2)(U:Config n)(x:Site n)(p:List Step):
    signedTransport (gaugeFrame g U) x p=g x*signedTransport U x p*(g (endSigned x p))⁻¹:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,endSigned]
  | cons s p ih=>
    simp only [signedTransport,endSigned,ih]
    cases s with
    | inl j=>simp [stepUnit,stepEnd,gaugeFrame] <;> group
    | inr j=>simp [stepUnit,stepEnd,gaugeFrame,advance_retreat] <;> group

theorem actualOldNativeGaugeTransportBlock432(g:Site n→SU2)(U:Config n)(x:Site n)(p:List Step):
    actualOldNativeAdjointBlock432 (signedTransport (gaugeFrame g U) x p)=
      adMatrix (g x)*actualOldNativeAdjointBlock432 (signedTransport U x p)*adMatrix ((g (endSigned x p))⁻¹):=by
  change adMatrix (signedTransport (gaugeFrame g U) x p)=_
  rw [actualOldNativeGaugeTransport432,adjoint_mul,adjoint_mul]
  rfl

theorem actualOldNativeGaugeBandDifferenceBlock432(g:Site n→SU2)(U:Config n)(x:Site n)(p:ActualOldNativeTwoBandPaths432):
    actualOldNativeBandColorDifference432 (gaugeFrame g U) x p=
      adMatrix (g x)*actualOldNativeBandColorDifference432 U x p*adMatrix ((g (endSigned x (actualOldNativeBandJoinedRoute432 p)))⁻¹):=by
  have hNet:∀i,signedNet (actualOldNativeBandJoinedRoute432 p) i=actualOldNativeBandTotalLift432 p i:=by
    intro i
    simp [actualOldNativeBandJoinedRoute432,actualOldNativeBandRoute432,actualOldNativeBandTotalLift432,signedNet_append,actualOrderedLiftNet]
  have hEnd:endSigned x (actualOldNativeBandComparisonRoute432 p)=endSigned x (actualOldNativeBandJoinedRoute432 p):=
    actualOldNativeCommonCanonicalSameNetEnd432 x (actualOldNativeBandJoinedRoute432 p) _ hNet
  unfold actualOldNativeBandColorDifference432
  rw [actualOldNativeGaugeTransportBlock432,actualOldNativeGaugeTransportBlock432,hEnd,mul_sub,sub_mul]

theorem actualOldNativeGaugeBandHSsqTrace432(A:ActualColorBlock):
    actualOldNativeBandColorHSsq432 A=((Aᴴ*A).trace).re:=by
  unfold actualOldNativeBandColorHSsq432 Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.sq_norm]
  simpa only [Complex.ofReal_re,Complex.star_def] using congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z:=A j i))

theorem actualOldNativeGaugeBandHSsqConj432(A:ActualColorBlock)(x y:SU2):
    actualOldNativeBandColorHSsq432 (adMatrix x*A*adMatrix (y⁻¹))=actualOldNativeBandColorHSsq432 A:=by
  rw [actualOldNativeGaugeBandHSsqTrace432,actualOldNativeGaugeBandHSsqTrace432,adjoint_inverse]
  let X:=adMatrix x
  let Y:=adMatrix y
  change (((X*A*Yᴴ)ᴴ)*(X*A*Yᴴ)).trace.re=(Aᴴ*A).trace.re
  have hx:Xᴴ*X=1:=adjoint_unitaryL x
  have hy:Yᴴ*Y=1:=adjoint_unitaryL y
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_mul]
  have he:(Y*(Aᴴ*Xᴴ))*(X*A*Yᴴ)=Y*(Aᴴ*A)*Yᴴ:=by
    calc
      _=Y*(Aᴴ*(Xᴴ*X)*A)*Yᴴ:=by simp only [mul_assoc]
      _=_:=by rw [hx,mul_one]
  rw [he,Matrix.trace_mul_comm,←mul_assoc,hy,one_mul]

theorem actualOldNativeGaugeBandCappedDifference432(g:Site n→SU2)(U:Config n)(x:Site n)(p:ActualOldNativeTwoBandPaths432)(η K:ℝ):
    actualOldNativeBandCappedDifference432 (gaugeFrame g U) x η K p=
      adMatrix (g x)*actualOldNativeBandCappedDifference432 U x η K p*
        adMatrix ((g (endSigned x (actualOldNativeBandJoinedRoute432 p)))⁻¹):=by
  unfold actualOldNativeBandCappedDifference432
  dsimp only
  rw [actualOldNativeGaugeBandDifferenceBlock432,actualOldNativeGaugeBandHSsqConj432,mul_smul_comm,smul_mul_assoc]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaugeTransport432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaugeBandCappedDifference432
