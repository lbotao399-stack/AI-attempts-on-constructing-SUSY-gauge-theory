import Step05ActualRawTopPhysicalRealChartSeries432Rebound
import Step05ActualRawTopSignedSquareDecode432
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators Matrix.Norms.L2Operator

/-- Actual physical color projection is real-linear, not a
complex-linear map on arbitrary complex analytic matrices. -/
def rawTopColorCoeffLinear432(a:Fin 3):Mat2→ₗ[ℝ]ℝ where
  toFun M:=colorCoeff M a
  map_add' A B:=colorCoeff_add A B a
  map_smul' r M:=by
    change colorCoeff ((r:ℂ) • M) a=r*colorCoeff M a
    exact colorCoeff_smul r M a

def rawTopColorCoeffCLM432(a:Fin 3):Mat2→L[ℝ]ℝ:=
  (rawTopColorCoeffLinear432 a).toContinuousLinearMap

def rawTopLieProjectionLinear432:Mat2→ₗ[ℝ]Mat2 where
  toFun M:=∑ a:Fin 3,(colorCoeff M a:ℂ) • colorBasis a
  map_add' A B:=by
    simp only [colorCoeff_add,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]
  map_smul' r M:=by
    change (∑ a:Fin 3,(colorCoeff ((r:ℂ) • M) a:ℂ) • colorBasis a)=
      (r:ℂ) • (∑ a:Fin 3,(colorCoeff M a:ℂ) • colorBasis a)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [colorCoeff_smul,Complex.ofReal_mul,smul_smul]

def rawTopLieProjectionCLM432:Mat2→L[ℝ]Mat2:=
  rawTopLieProjectionLinear432.toContinuousLinearMap

variable {n:ℕ}[NeZero n]
theorem rawTopPhysicalFacePathGroup432(U:Config n)(x:Site n)(i j:Fin 4):
    signedTransport U x (rawTopPhysicalFaceRoute432 i j)=rawTopPositiveSquareGroup432 U x i j:=by
  simp only [rawTopPhysicalFaceRoute432,signedTransport,stepEnd,stepUnit,rawTopPositiveSquareGroup432,mul_one]
  simp [←advance_retreat_comm (advance x i) i j,retreat_advance,mul_assoc]

/-- Exact real compact physical face curvature series,
by the native actual path matrix series and real color map. -/
theorem rawTopPhysicalFaceSeries432(A:RawTopPhysicalPotential432 n)(w:ℝ)
    (x:Site n)(i j:Fin 4)(a:Fin 3):
    HasSum (fun k=>w^k*rawTopPhysicalFaceCoeff432 A x i j k a)
      (curvature (rawTopPositiveSquareGroup432 (rawTopPhysicalRealFrame432 A w) x i j) a):=by
  have h:=rawTopPhysicalRealPathHasSum432 A w x (rawTopPhysicalFaceRoute432 i j)
  rw [rawTopPhysicalFacePathGroup432] at h
  have h' := (rawTopColorCoeffCLM432 a).hasSum h
  simpa [rawTopColorCoeffCLM432,rawTopColorCoeffLinear432,rawTopPhysicalFaceCoeff432,
    curvature,←Complex.ofReal_pow,colorCoeff_smul] using h'

theorem rawTopPhysicalFaceLieSeries432(A:RawTopPhysicalPotential432 n)(w:ℝ)
    (x:Site n)(i j:Fin 4):
    HasSum (fun k=>(w:ℂ)^k • rawTopPhysicalFaceLieCoeff432 A x i j k)
      (rawTopLieProjectionCLM432
        (fundamental (rawTopPositiveSquareGroup432 (rawTopPhysicalRealFrame432 A w) x i j))):=by
  have h:=rawTopPhysicalRealPathHasSum432 A w x (rawTopPhysicalFaceRoute432 i j)
  rw [rawTopPhysicalFacePathGroup432] at h
  have h':=rawTopLieProjectionCLM432.hasSum h
  simpa [rawTopLieProjectionCLM432,rawTopLieProjectionLinear432,
    rawTopPhysicalFaceLieCoeff432,rawTopPhysicalFaceCoeff432,←Complex.ofReal_pow,
    colorCoeff_smul,Finset.smul_sum,smul_smul] using h'

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalFaceSeries432
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalFaceLieSeries432
