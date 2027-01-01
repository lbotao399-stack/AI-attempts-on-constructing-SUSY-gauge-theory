import ActualFirstStationaryRootFrameTangent432
import ActualFirstStationaryK1RootedFiniteMean432
import Mathlib.Analysis.Complex.Basic

/-! True ordinary stationary connector derivative before sample
averaging. Complete original root-fixed frames on both ends and
literal straight L path. Then the original iPauli color read is a
real linear functional; no normalization factor in K1. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {IL IR JL JR:Type}
  [Fintype IL][Nonempty IL][DecidableEq IL][Fintype JL]
  [Fintype IR][Nonempty IR][DecidableEq IR][Fintype JR]
variable (L J:ℕ)
variable (WL:ActualFramePairRoutes n IL JL)(WR:ActualFramePairRoutes n IR JR)
variable (R:ActualOrdinaryBondStationaryRoster n L J IL IR)

def actualOrdinaryConnectorTangent432
    (A:ActualFrameInput n)(d:ActualFirstVariableOffsetChoice L J):Fin 3→ℝ:=
  fun c=>actualOrdinaryRootFrameTangent432 WL R.leftRoot (R.left d) A c+
    sumSigned (fun e=>A (e,c)) (WL.site (R.left d))
      (List.replicate L (.inl R.axis))-
    actualOrdinaryRootFrameTangent432 WR R.rightRoot (R.right d) A c

theorem actualOrdinaryConnectorTangentEntries432
    (A:ActualFrameInput n)(d:ActualFirstVariableOffsetChoice L J)(i j:Fin 2):
    HasDerivAt (fun t=>actualOrdinaryBondConnectorGerm L J WL WR R A t d i j)
      (actualFrameLie (actualOrdinaryConnectorTangent432 L J WL WR R A d) i j) 0:=by
  let F:=fun t=>actualOrdinaryRootedFrameGerm WL R.leftRoot (R.left d) A t
  let P:=fun t:ℝ=>actualFramePathMatrix (fun _=>1) (t • A)
    (WL.site (R.left d)) (List.replicate L (.inl R.axis))
  let G:=fun t=>actualOrdinaryRootedFrameInverseGerm WR R.rightRoot (R.right d) A t
  have hF:F 0=1:=actualOrdinaryRootedFrameGermZero432 WL _ _ A
  have hP:P 0=1:=actualFrameFlatPathAtZero432 A _ _
  have hG:G 0=1:=actualOrdinaryRootedFrameInverseGermZero432 WR _ _ A
  have dFP:=actualFrameFlatMulTangent432 F P _ _ hF hP
    (actualOrdinaryRootedFrameGermTangent432 WL _ _ A)
    (actualFrameFlatPathTangent432 A _ _)
  have hd:=actualFrameFlatMulTangent432 (fun t=>F t*P t) G _ _
    (by rw [hF,hP,one_mul]) hG dFP
    (actualOrdinaryRootedFrameInverseGermTangent432 WR _ _ A) i j
  convert hd using 1
  · rfl
  · rw [←actualFrameLieAdd432,←actualFrameLieAdd432]
    congr 1
    funext c
    simp [actualOrdinaryConnectorTangent432,Pi.add_apply,Pi.neg_apply]
    ring

theorem actualFrameLieColorCoeff432 (v:Fin 3→ℝ)(c:Fin 3):
    colorCoeff (actualFrameLie v) c=v c:=by
  unfold actualFrameLie
  simp [colorCoeff_sum,colorCoeff_smul,colorCoeff_basis]

theorem actualColorCoeffEntryDerivative432
    (F:ℝ→Mat2)(V:Mat2)
    (h:∀i j,HasDerivAt (fun t=>F t i j) (V i j) 0)
    (c:Fin 3):
    HasDerivAt (fun t=>colorCoeff (F t) c) (colorCoeff V c) 0:=by
  have hRe (i j:Fin 2):HasDerivAt (fun t=>(F t i j).re) (V i j).re 0:=by
    simpa using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h i j)
  have hIm (i j:Fin 2):HasDerivAt (fun t=>(F t i j).im) (V i j).im 0:=by
    simpa using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h i j)
  fin_cases c
  · simp_rw [(colorCoeff_formula _).1]
    exact ((hIm 0 1).add (hIm 1 0)).div_const 2
  · simp_rw [(colorCoeff_formula _).2.1]
    exact ((hRe 0 1).sub (hRe 1 0)).div_const 2
  · simp_rw [(colorCoeff_formula _).2.2]
    exact ((hIm 0 0).sub (hIm 1 1)).div_const 2

theorem actualOrdinaryConnectorTangentColor432
    (A:ActualFrameInput n)(d:ActualFirstVariableOffsetChoice L J)(c:Fin 3):
    HasDerivAt (fun t=>actualOrdinaryPredictorLieRead
      (actualOrdinaryBondConnectorGerm L J WL WR R A t d) c)
      (actualOrdinaryConnectorTangent432 L J WL WR R A d c) 0:=by
  have h:=actualColorCoeffEntryDerivative432 _ _
    (actualOrdinaryConnectorTangentEntries432 L J WL WR R A d) c
  rw [actualFrameLieColorCoeff432] at h
  exact h

/-- Constant real Lie-coordinate read commutes with actual J-fold
uniform mean. The weight is literal real L^{-4J}, not new fit. -/
theorem actualOrdinaryBondAverageLieReadMean432
    (A:ActualFrameInput n)(t:ℝ)(c:Fin 3):
    actualOrdinaryBondAverageLieGerm L J WL WR R A t c=
      ∑ d:ActualFirstVariableOffsetChoice L J,
        ((1:ℝ)/(L:ℝ)^(4*J))*actualOrdinaryPredictorLieRead
          (actualOrdinaryBondConnectorGerm L J WL WR R A t d) c:=by
  change colorCoeff ((1/(L:ℂ)^(4*J)) •
    ∑d:ActualFirstVariableOffsetChoice L J,
      actualOrdinaryBondConnectorGerm L J WL WR R A t d) c=_
  rw [show (1/(L:ℂ)^(4*J))=((1/(L:ℝ)^(4*J):ℝ):ℂ) by push_cast; rfl]
  rw [colorCoeff_smul,colorCoeff_sum,Finset.mul_sum]
  rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryConnectorTangentColor432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBondAverageLieReadMean432
