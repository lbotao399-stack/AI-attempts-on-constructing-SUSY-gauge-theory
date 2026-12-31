import ActualOldReverseUniformOuterReference432
import ActualCompleteRepairTreeLiftSeamSource

/-! Literal original §11 reverse selected local outer
record. Current physical output V fixed, uniform pre-eligibility
site/bond tags, true independent trees and frozen fine Haar.
The localF callback contains actual U-dependent likelihood
in the complete Used/owner coefficient. No forward raw noise
density or extra complex bond ratio. Actual retained local
read/integrability receipts only. Source-only. -/
namespace XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link Config gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualCompleteRepairTreeLiftSeamSource
noncomputable section

variable {n m:ℕ}{S O:Type*}{A B T I J:Type*}
  [Fintype A][Nonempty A][Fintype B][Nonempty B]
  [Fintype T][Fintype I][Fintype J]
variable {C Aux G X:Type*}[Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux]
  [Fintype G][Nonempty G][Fintype X]
variable {p:Site m→Prop}{r:Link m→Prop}{q:Site m→Prop}
  [DecidablePred p][DecidablePred r][DecidablePred q]

/-- Exact positivity and norm contraction on original
reverse uniform outer probabilities, not the forward
physical conditional law. Only complete actual retained
local observers require caps. -/
theorem actualOldReverseUniformLocalRepairRecordBound432
    (U:S→Config n)(treeW:Site m→T→ℝ)
    (treeUnit:∀s,∑t:T,treeW s t=1)(treePositive:∀s t,0≤treeW s t)
    (out:S→OriginalWholeTag944 m A B (Site m→T)→((I⊕J)→SU2)→O)
    (Adm:(O→ℂ)→Prop)
    (integral:∀x F,Adm F→∀tag,
      Integrable (fun V:(I⊕J)→SU2=>F (out x tag V))
        (Measure.pi fun _ :(I⊕J)=>gaugeHaar))
    (x:S)(len:C→ℕ)(hl:∀c,cycleTotal (len c)≠0)
    (R:RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X)
      (actualOldReverseUniformOuterRawStep432 U treeW treeUnit out Adm integral)
      x p r q len)
    (hF:∀i j k V,AuxIntegrable len (R.localF i j k V))
    (M:ℝ)(hM:0≤M)(hB:∀i j k V c a g t,‖R.localF i j k V c a g t‖≤M):
    ‖R.read‖≤M:=by
  let D:=actualOldReverseUniformOuterRawStep432 U treeW treeUnit out Adm integral
  have hW:∀tag,0≤originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) tag:=by
    intro tag
    apply originalWholeWeightNonneg944
    · intro U p a
      exact actualOldUniformReferenceNonneg432 A a
    · intro U a e b
      exact actualOldUniformReferenceNonneg432 B b
    · intro U a b t
      exact actualOldWholeTreeWeightNonneg432 (Equiv.refl _) treeW treePositive t
  unfold RepairTreeRecord.read completeRepairRead
  apply actualCompleteRawNormFromPhysicalUnit432 D (by norm_num) x _ R.admitted hW M hM
  intro tag V
  have he:R.F (D.out x tag V)=
      R.localF (fun s=>tag.1 s) (fun e=>tag.2.1 e)
        (fun s=>tag.2.2 s) (V∘Sum.inl):=by
    funext c a g t
    exact R.readQuery tag V c a g t
  rw [he]
  exact actualRepairAuxNormBound432 len hl _ (hF _ _ _ _) M hM (hB _ _ _ _)

end
end XuGap
