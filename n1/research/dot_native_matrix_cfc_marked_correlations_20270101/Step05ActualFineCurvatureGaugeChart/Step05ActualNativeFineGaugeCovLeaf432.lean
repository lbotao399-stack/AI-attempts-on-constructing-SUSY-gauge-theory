import Step05ActualRawTopPhysicalCovariantFaceSeries432Rebound
import ActualOldNativeCurvatureAdjointCore432
import ActualOldNativeRawUniformGaugeSupport432

/-! Exact original arbitrary physical covariant face leaf (not
just flat jet). Same true native signed path, Lie projection and
colorCoeff as the original physical ell and C3/C4 terms. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def rawTopNativePhysicalCovFaceGroup432(U:Config n)(x:Site n)(p:List Step)(i j:Fin 4):SU2:=
  let W:=signedTransport U x p
  W*rawTopPositiveSquareGroup432 U (endSigned x p) i j*W⁻¹

theorem rawTopNativePositiveFaceGauge432(U:Config n)(g:Site n→SU2)(x:Site n)(i j:Fin 4):
    rawTopPositiveSquareGroup432 (actualOldLocalGaugeField432 g U) x i j=
      g x*rawTopPositiveSquareGroup432 U x i j*(g x)⁻¹:=by
  unfold rawTopPositiveSquareGroup432 actualOldLocalGaugeField432
  simp only [Prod.fst,Prod.snd]
  rw [advance_comm x i j]
  group

theorem rawTopNativePhysicalCovFaceGauge432(U:Config n)(g:Site n→SU2)(x:Site n)(p:List Step)(i j:Fin 4):
    rawTopNativePhysicalCovFaceGroup432 (actualOldLocalGaugeField432 g U) x p i j=
      g x*rawTopNativePhysicalCovFaceGroup432 U x p i j*(g x)⁻¹:=by
  unfold rawTopNativePhysicalCovFaceGroup432
  rw [actualOldLocalGaugeTransport432,rawTopNativePositiveFaceGauge432]
  group

theorem rawTopNativeLieProjectionFundamental432(U:SU2):
    rawTopLieProjectionCLM432 (fundamental U)=fundamental U-((fundamental U 0 0).re:ℂ)•(1:Mat2):=by
  have h:=actualOldNativeFundamentalColorExpand432 U
  change (∑a:Fin 3,(curvature U a:ℂ)•colorBasis a)=_
  nth_rw 1 [h]
  abel

theorem rawTopNativePhysicalRealCovLeafRead432(A:RawTopPhysicalPotential432 n)(w:ℝ)
    (x:Site n)(p:List Step)(i j:Fin 4)(a:Fin 3):
    rawTopRealCovFaceValue432 A w x p i j a=
      curvature (rawTopNativePhysicalCovFaceGroup432 (rawTopPhysicalRealFrame432 A w) x p i j) a:=by
  unfold rawTopRealCovFaceValue432 rawTopNativePhysicalCovFaceGroup432 curvature
  dsimp only
  rw [rawTopNativeLieProjectionFundamental432,fund_mul,fund_mul,fund_inv]
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,fund_unitaryR,sub_eq_add_neg,←neg_smul,←Complex.ofReal_neg,colorCoeff_add,colorCoeff_smul]
  have h0:colorCoeff (1:Mat2) a=0:=by simp [colorCoeff,traceReal,colorBasis_trace]
  rw [h0,mul_zero,add_zero]

theorem rawTopNativePhysicalCovColorGauge432(U:Config n)(g:Site n→SU2)(x:Site n)
    (p:List Step)(i j:Fin 4):
    curvature (rawTopNativePhysicalCovFaceGroup432 (actualOldLocalGaugeField432 g U) x p i j)=
    actualOldNativeAdjointReal432 (g x)*ᵥcurvature (rawTopNativePhysicalCovFaceGroup432 U x p i j):=by
  rw [rawTopNativePhysicalCovFaceGauge432,actualOldNativeCurvatureConjugate432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalRealCovLeafRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCovColorGauge432
