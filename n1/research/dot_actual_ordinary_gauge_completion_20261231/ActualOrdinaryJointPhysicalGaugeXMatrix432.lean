import ActualOrdinaryJointPhysicalGaugeX432
import ActualOrdinaryJointCompletedQ432

/-! Actual unit-column X matrix reconstructs the actual full
centered pair response, prior to norm price. Finite linearity of
complete signed physical path and ordered sample roster, then
literal actual XR=I and Pfine Rtot=Rfine. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualStationaryLinearPathFiniteCombination432 {K:Type}[Fintype K]
    (w:K→ℝ)(A:K→FirstStationaryPotential N)(c:Fin 3)(x:Paper.Lattice N)(p:List Step):
    actualStationaryLinearPathIntegral (fun e=>∑j:K,w j*A j e) c x p=
      ∑j:K,w j*actualStationaryLinearPathIntegral (A j) c x p:=by
  induction p generalizing x with
  | nil=>simp [actualStationaryLinearPathIntegral]
  | cons s p ih=>
    rcases s with i|i <;>
      simp [actualStationaryLinearPathIntegral,ih,mul_add,Finset.sum_add_distrib,
        mul_neg,Finset.sum_neg_distrib]

theorem actualFiniteWeightedTripleExchange432
    {P Q K:Type}[Fintype P][Fintype Q][Fintype K]
    (w:K→ℝ)(f:P→Q→K→ℝ):
    (∑p:P,∑q:Q,∑k:K,w k*f p q k)=
      ∑k:K,w k*(∑p:P,∑q:Q,f p q k):=by
  calc
    _=∑p:P,∑k:K,∑q:Q,w k*f p q k:=by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_comm
    _=∑k:K,∑p:P,∑q:Q,w k*f p q k:=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [←Finset.mul_sum]

/-- Exchange only the actual finite ordered source sums. -/
theorem actualOrdinaryPairAverageFiniteCombination432 {K:Type}[Fintype K]
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(w:K→ℝ)(A:K→FirstStationaryPotential N)
    (y:Paper.Lattice M)(i:I)(c:Fin 3):
    actualOrdinaryJointPairAverage432 step data cutF (fun e=>∑j:K,w j*A j e) y i c=
      ∑j:K,w j*actualOrdinaryJointPairAverage432 step data cutF (A j) y i c:=by
  unfold actualOrdinaryJointPairAverage432
  simp_rw [actualStationaryLinearPathFiniteCombination432]
  rw [actualFiniteWeightedTripleExchange432]
  simp [Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

theorem actualOrdinaryPairMeanFiniteCombination432 {K:Type}[Fintype K]
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(w:K→ℝ)(A:K→FirstStationaryPotential N)
    (y:Paper.Lattice M)(c:Fin 3):
    actualOrdinaryJointPairMean432 step data cutF (fun e=>∑j:K,w j*A j e) y c=
      ∑j:K,w j*actualOrdinaryJointPairMean432 step data cutF (A j) y c:=by
  unfold actualOrdinaryJointPairMean432
  simp_rw [actualOrdinaryPairAverageFiniteCombination432]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

theorem actualOrdinaryPairXFiniteCombination432 {K:Type}[Fintype K]
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (w:K→ℝ)(v:K→ActualJointTangent432 N M→ℝ):
    actualOrdinaryJointPairX432 step data cutF read (fun e=>∑j:K,w j*v j e)=
      fun e=>∑j:K,w j*actualOrdinaryJointPairX432 step data cutF read (v j) e:=by
  funext e
  unfold actualOrdinaryJointPairX432
  simp_rw [actualOrdinaryPairAverageFiniteCombination432,
    actualOrdinaryPairMeanFiniteCombination432,mul_sub,mul_add,mul_neg,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib]

theorem actualJointPhysicalUnitExpansion432 {K:Type}[Fintype K][DecidableEq K]
    (v:K→ℝ): (fun e=>∑j:K,v j*actualJointPhysicalUnit432 j e)=v:=by
  funext e
  simp [actualJointPhysicalUnit432,mul_ite]

/-- Actual numerical matrix built from unit columns equals its
physical linear X on arbitrary full joint tangent. -/
theorem actualOrdinaryJointXMatrixReadFromActual432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF)
    (v:ActualJointTangent432 N M→ℝ):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointXMatrix432 step data cutF read *ᵥ v=
      actualOrdinaryJointXAction432 step data cutF read v:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  have hX:=actualOrdinaryJointPairXFromActual432 step hNM cutC cutF lift r0 σ hcover hroot read
  rw [hX v]
  have hc:=actualOrdinaryPairXFiniteCombination432 step data cutF read v actualJointPhysicalUnit432
  rw [actualJointPhysicalUnitExpansion432] at hc
  funext e
  unfold Matrix.mulVec dotProduct actualOrdinaryJointXMatrix432
  simp_rw [hX]
  rw [congrFun hc e]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualOrdinaryJointPfineRtot432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF):
    actualOrdinaryJointPfine432 N M*actualOrdinaryJointRTotMatrix432 step data cutF read=
      actualOrdinaryJointRFineMatrix432 N:=by
  ext i j
  simp [Matrix.mul_apply,actualOrdinaryJointPfine432,actualOrdinaryJointRTotMatrix432,
    actualOrdinaryJointRFineMatrix432,actualOrdinaryJointRtot432]

theorem actualOrdinaryJointXMatrixRtotFromActual432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointXMatrix432 step data cutF read *
      actualOrdinaryJointRTotMatrix432 step data cutF read=1:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  ext i j
  change (actualOrdinaryJointXMatrix432 step data cutF read *ᵥ
      actualOrdinaryJointRtot432 step data cutF read (actualJointPhysicalUnit432 j)) i=_
  rw [actualOrdinaryJointXMatrixReadFromActual432 step hNM cutC cutF lift r0 σ hcover hroot,
    actualOrdinaryJointXGaugeFromActual432 step hNM cutC cutF lift r0 σ hcover hroot]
  simp [actualJointPhysicalUnit432,Matrix.one_apply]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointXMatrixRtotFromActual432
