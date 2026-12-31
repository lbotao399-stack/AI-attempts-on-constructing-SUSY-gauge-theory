import ActualFlagshipFineMixedGaugeTerms432
import ActualFlagshipBareP3DirectionalGaugeZero432

/-! Exact physical soft mixed row reduction: actual Z1 gauge
zero and the literal second physical centered connector
covariance suffice. hZ2 is the actual group-jet coefficient
identity, not an assumed cubic force Ward. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFlagshipSoftMixedNoise432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (v:ActualJointTangent432 N M→ℝ)(B:FirstStationaryPotential M)
    (u:ActualJointGaugeSite432 N→ℝ)
    (hZ1linear:∀w:ActualJointTangent432 N M→ℝ,
      actualOrdinaryJointZ1_432 step data cutF read (v+w)=
        actualOrdinaryJointZ1_432 step data cutF read v+
        actualOrdinaryJointZ1_432 step data cutF read w)
    (hZ1g:actualOrdinaryJointZ1_432 step data cutF read
      (actualOrdinaryJointRtot432 step data cutF read u)=0)
    (hZ2:
      let R:=actualOrdinaryJointRtot432 step data cutF read u
      let b:=actualFlagshipMixedGaugeJoint432 step data cutF read v u
      let Z2:=fun w:ActualJointTangent432 N M→ℝ=>
        actualFlagshipJointBondZ2_432 step data cutF read
          (fun e=>w (.inl e)) (fun e=>w (.inr e))
      Z2 (v+R)-Z2 v-Z2 R+actualOrdinaryJointZ1_432 step data cutF read b=0):
    let R:=actualOrdinaryJointRtot432 step data cutF read u
    let b:=actualFlagshipMixedGaugeJoint432 step data cutF read v u
    let n2:=fun (w:ActualJointTangent432 N M→ℝ)(C:FirstStationaryPotential M)=>
      actualFlagshipJointNoise2Explicit432 step data cutF read
        (fun e=>w (.inl e)) (fun e=>w (.inr e)) C
    n2 (v+R) B-n2 v B-n2 R 0-
      actualOrdinaryJointZ1_432 step data cutF read b=0:=by
  dsimp only at hZ2 ⊢
  funext e
  let R:=actualOrdinaryJointRtot432 step data cutF read u
  let b:=actualFlagshipMixedGaugeJoint432 step data cutF read v u
  have h:=congrFun hZ2 e
  have hlin:=hZ1linear R
  rw [hZ1g,add_zero] at hlin
  unfold actualFlagshipJointNoise2Explicit432
  -- Sum.elim of the actual two restrictions is the original
  -- physical tangent. No duplicated noise.
  have hre (w:ActualJointTangent432 N M→ℝ):
      Sum.elim (fun e=>w (.inl e)) (fun e=>w (.inr e))=w:=by
    funext j
    cases j <;> rfl
  simp_rw [hre,hlin,hZ1g,Pi.zero_apply]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.zero_apply,
    actualFlagshipColorBracketExplicit432] at h ⊢
  split <;> try split <;> linarith only [h]

end Step17Source.Occupied.Marked
