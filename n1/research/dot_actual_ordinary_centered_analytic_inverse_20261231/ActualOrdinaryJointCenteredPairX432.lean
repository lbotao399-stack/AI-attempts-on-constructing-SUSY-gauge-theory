import ActualOrdinaryJointCenteredLinear432
import Mathlib.Tactic.Ring

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Literal actual fixed complete pair path first integral.
Native root/site converts by existing actual centered map,
the stored path (including orientation/predecessor) is not
reoptimized. True path endpoint agreement needs actual patch
source and wrap geometry. -/
def actualOrdinaryJointPairAverage432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)
    (y:Paper.Lattice M)(i:I)(c:Fin 3):ℝ:=
  (1/((Fintype.card I:ℝ)*(Fintype.card FrameOrder:ℝ)))*
  ∑ u:I,∑ π:FrameOrder,
    actualStationaryLinearPathIntegral A c
      (actualStationaryNativeCenterEquiv N step.L cutF ((data.patch y).site i))
      ((data.patch y).pair i u π)

/-- Actual weighted centering of the complete pair response.
No alternate frame or arbitrary row fit. -/
def actualOrdinaryJointPairMean432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)
    (y:Paper.Lattice M)(c:Fin 3):ℝ:=
  (1/(step.L:ℝ)^(4*step.J))*
    ∑ d:ActualFirstVariableOffsetChoice step.L step.J,
      actualOrdinaryJointPairAverage432 step data cutF A y
        (actualOrdinaryJointSample432 step data y d) c

/-- Actual X(0) fine part as centered complete pair response
plus literal coarse-frame χ replication, source row for original
(9.16)/(9.21). -/
def actualOrdinaryJointPairX432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (v:ActualJointTangent432 N M→ℝ):ActualJointGaugeSite432 N→ℝ:=
  fun e=>
    let y:=actualOrdinaryJointParent432 step e.1
    let A:FirstStationaryPotential N:=fun i=>v (.inl i)
    -v (.inr (y,e.2))+
      actualOrdinaryJointPairAverage432 step data cutF A y (read.member e.1) e.2-
      actualOrdinaryJointPairMean432 step data cutF A y e.2

/-- Exact actual centering cancels preliminary/root constant.
hframe is literal normalized Y first derivative after root
normalization (actual positive complete pair objective); hmass is
the actual ordered J-fold sample mass-one identity. No uniform
operator estimate assumed in this finite arithmetic. -/
theorem actualOrdinaryJointPairX_eq432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (v:ActualJointTangent432 N M→ℝ)
    (hmass:(1/(step.L:ℝ)^(4*step.J))*
      (Fintype.card (ActualFirstVariableOffsetChoice step.L step.J):ℝ)=1)
    (hframe:∀(y:Paper.Lattice M)(i:I)(c:Fin 3),
      actualOrdinaryJointRootedFrame1_432 step data cutF read (fun j=>v (.inl j)) y i c=
        actualOrdinaryJointPairAverage432 step data cutF (fun j=>v (.inl j)) y
          (actualOrdinaryJointRoot432 step data y) c-
        actualOrdinaryJointPairAverage432 step data cutF (fun j=>v (.inl j)) y i c):
    actualOrdinaryJointXAction432 step data cutF read v=
    actualOrdinaryJointPairX432 step data cutF read v:=by
  funext e
  unfold actualOrdinaryJointXAction432 actualOrdinaryJointPairX432
    actualOrdinaryJointCenter1_432 actualOrdinaryJointPairMean432
  simp only [hframe,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  -- The complete ordered offset mass multiplies only the fixed
  -- root frame term; multiplying out cancels it exactly.
  simp only [mul_sub,←mul_assoc,hmass,one_mul]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointPairX_eq432
