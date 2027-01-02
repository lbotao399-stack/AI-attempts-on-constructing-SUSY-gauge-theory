import ActualOldPhysicalPathJetReentry432
import ActualOldNativePhysicalInputInsertion432
import ActualOldNativeRawBasedMinUnique432
import ActualFramePairChordSquare432
import ActualOldNativePathJetOneLinearCore432
import ActualOldNativeCurvatureJetDeltaRebound432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

/-- Actual original path matrix, without a Step05 ambient product-jet
import. The original group insertion and same path read are exact. -/
theorem actualOldNativeAnnularFramePathGroupThin432(U:Config n)(w:ActualFrameInput n)
    (x:Site n)(p:List Step):
    actualFramePathMatrix U w x p=fundamental (signedTransport (actualOldPhysicalInsertedField432 U w) x p):=by
  rw [←actualOldRawFramePathGroupAtZero432,actualOldPhysicalPathGroupInsertion432,actualFramePathGroupRead432]

/-- Original real color read of the exact original entrywise first
path derivative, using the literal iPauli trace formula. -/
theorem actualOldNativeColorCoeffLineDeriv432(F:ℝ→Mat2)(D:Mat2)(s:ℝ)(c:Fin 3)
    (h:∀i j,HasDerivAt (fun t=>F t i j) (D i j) s):
    HasDerivAt (fun t=>colorCoeff (F t) c) (colorCoeff D c) s:=by
  have hr(i j:Fin 2):HasDerivAt (fun t=>(F t i j).re) (D i j).re s:=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (h i j)
  have hi(i j:Fin 2):HasDerivAt (fun t=>(F t i j).im) (D i j).im s:=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (h i j)
  fin_cases c
  · change HasDerivAt (fun t=>colorCoeff (F t) (0:Fin 3)) (colorCoeff D (0:Fin 3)) s
    have he:(fun t=>colorCoeff (F t) (0:Fin 3))=
        fun t=>((F t 0 1).im+(F t 1 0).im)/2:=funext fun t=>(colorCoeff_formula (F t)).1
    rw [he,(colorCoeff_formula D).1]
    exact ((hi 0 1).add (hi 1 0)).div_const 2
  · change HasDerivAt (fun t=>colorCoeff (F t) (1:Fin 3)) (colorCoeff D (1:Fin 3)) s
    have he:(fun t=>colorCoeff (F t) (1:Fin 3))=
        fun t=>((F t 0 1).re-(F t 1 0).re)/2:=funext fun t=>(colorCoeff_formula (F t)).2.1
    rw [he,(colorCoeff_formula D).2.1]
    exact ((hr 0 1).sub (hr 1 0)).div_const 2
  · change HasDerivAt (fun t=>colorCoeff (F t) (2:Fin 3)) (colorCoeff D (2:Fin 3)) s
    have he:(fun t=>colorCoeff (F t) (2:Fin 3))=
        fun t=>((F t 0 0).im-(F t 1 1).im)/2:=funext fun t=>(colorCoeff_formula (F t)).2.2
    rw [he,(colorCoeff_formula D).2.2]
    exact ((hi 0 0).sub (hi 1 1)).div_const 2

/-- Same physical Lie input is the sum of all original one-hot
stored-color inputs. The first path jet is exactly linear in that
input, including actual reverse stored reads. -/
theorem actualOldNativePhysicalLieInputSum432(w:ActualFrameInput n):
    actualOldPhysicalLieInput432 w=
      ∑q:Link n×Fin 3,(w q:ℂ)•oneStoredColor q.1 q.2:=by
  classical
  funext e
  simp only [actualOldPhysicalLieInput432,actualFrameLie,Finset.sum_apply,Pi.smul_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp [oneStoredColor,Finset.sum_ite_eq']

/-- Exact first physical directional jet is the finite original
DF contraction (not a fitted directional derivative). -/
theorem actualOldNativePhysicalFirstJetSum432(U:Config n)(w:ActualFrameInput n)(x:Site n)
    (μ ν:Fin 4)(c:Fin 3):
    colorCoeff (pathJet U (actualOldPhysicalLieInput432 w) x
      (nativeSelectedFaceRoute μ ν) 1) c=
      ∑q:Link n×Fin 3,w q*actualNativeCurvatureJet U x μ ν q.1 q.2 c:=by
  classical
  let L:=actualOldNativePathJetOneLinear432 U x (nativeSelectedFaceRoute μ ν)
  change colorCoeff (L (actualOldPhysicalLieInput432 w)) c=_
  rw [actualOldNativePhysicalLieInputSum432,map_sum]
  simp_rw [map_smul]
  rw [colorCoeff_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [colorCoeff_smul]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularFramePathGroupThin432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorCoeffLineDeriv432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalLieInputSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalFirstJetSum432
