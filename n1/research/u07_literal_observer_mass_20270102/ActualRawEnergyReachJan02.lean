import ActualOldRegisteredSixEnergyStructuralReads432
import ActualOldRegisteredMixedEndpointCore432
import ActualOldNativeAllChannelSupportRadius432
import ActualOldNativeParentPathLipschitz432

/-! Original six-energy numerical RAW structural distance
leaves. M_f transports are copied, not raw; N and M_n
coarse reads are held V. Thus only fine and mismatch raw
fine paths and the separate raw Q predictor remain hard.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (R:ℕ)(t tc rsel:ℝ)
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val

/-- Actual kept same-level route has the original endpoint
and cut. Consequently its stored raw predecessor is within
the original path length. -/
theorem actualRawSameLevelEntryReachJan02(x y:Site N.val)(e:Link N.val)
    (he:e∈actualOldSameLevelEntryReads432 R x y):
    actualOldNativeReach432 x e.1 R:=by
  classical
  unfold actualOldSameLevelEntryReads432 at he
  obtain ⟨u,_,hu⟩:=Finset.mem_biUnion.mp he
  split at hu
  · rename_i hp
    exact actualOldNativeReachMonotone432 _ _ _ _ 
      (actualOldNativeReadEndpointsReach432 _ _ _ (List.mem_toFinset.mp hu)).1 hp.1
  · simp at hu

theorem actualRawSameLevelPossibleReachJan02 {n:ℕ}[NeZero n]
    (x y:Site n)(D:ℕ)(h:actualOldSameLevelPossible432 D x y):
    actualOldNativeReach432 x y D:=by
  obtain ⟨u,hu⟩:=h
  exact ⟨canonicalRoute (boundedLiftVector D u),hu.1,hu.2⟩

/-- Each actual raw face stored base has a path of length≤1
from the oriented face base. -/
theorem actualRawRegisteredFaceReachJan02(f:F)(e:Link N.val)
    (he:e∈actualOldRegisteredFaceReads432 f):
    actualOldNativeReach432 f.1 e.1 1:=by
  simp only [actualOldRegisteredFaceReads432,rawFaceReads,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with h|h|h|h
  · rw [h];exact ⟨[],by simp,rfl⟩
  · rw [h];exact ⟨[.inl (orderedFaceAxis f.2 0)],by simp,rfl⟩
  · rw [h];exact ⟨[.inl (orderedFaceAxis f.2 1)],by simp,rfl⟩
  · rw [h];exact ⟨[],by simp,rfl⟩

/-- Complete raw same-level fine ell row: all actual retained
candidate terms, including diagonal with empty transport,
plus every physical raw curvature plaquette. -/
theorem actualRawFineEReachJan02(f:FC F)(e:Link N.val)
    (he:e∈(actualOldFineERead432 (m:=M.val) R f).raw):
    actualOldNativeReach432 f.1.1 e.1 (R+1):=by
  classical
  unfold actualOldFineERead432 at he
  split at he
  · exact actualOldNativeReachMonotone432 _ _ _ _
      (actualRawRegisteredFaceReachJan02 f.1 e he) (by omega)
  · unfold actualOldReadBiUnion432 at he
    obtain ⟨q,hq,he⟩:=Finset.mem_biUnion.mp he
    rcases Finset.mem_union.mp he with he|he
    · exact actualOldNativeReachMonotone432 _ _ _ _
        (actualRawSameLevelEntryReachJan02 R f.1.1 q.1 e he) (by omega)
    · exact actualOldNativeReachTrans432 _ _ _ _ _
        (actualRawSameLevelPossibleReachJan02 f.1.1 q.1 R (Finset.mem_filter.mp hq).2)
        (actualRawRegisteredFaceReachJan02 q e he)

/-- True mixed structural M_f support gives a native path
from the fine source to the exact coarse center, not only
to an arbitrary representative of the parent. -/
theorem actualRawMixedPossibleReachJan02(x:Site N.val)(y:Site M.val)
    (h:actualOldMixedPossible432 step R x y):
    actualOldNativeReach432 x (fineCenter step.L step.hL hNM y) R:=by
  obtain ⟨u,hu⟩:=h
  let z:=boundedLiftVector R u
  refine ⟨canonicalRoute (registeredMixedDisplacement step.L
    (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z),hu.2,?_⟩
  exact actualOldRegisteredMixedEndpoint432 step hNM x y z hu.1

/-- True relaxed fine selector potential threshold has the
same log radius cut on every candidate, not only a failing
face. The original positive t and rsel are required. -/
theorem actualSelectorPotentialDistanceJan02(f q:F)
    (ht:0<t)(hs:0<rsel)
    (hq:q∈actualOldSelectorPotentialFaces432 t rsel f):
    registeredFaceDistance f q<rsel*Real.log (2/t):=by
  have h:(t*Real.exp (registeredFaceDistance f q/rsel))<2:=(Finset.mem_filter.mp hq).2
  have h1:Real.exp (registeredFaceDistance f q/rsel)<2/t:=(lt_div_iff₀ ht).2 (by linarith [mul_comm t (Real.exp (registeredFaceDistance f q/rsel))])
  have hlog:=Real.log_lt_log (Real.exp_pos _) h1
  rw [Real.log_exp] at hlog
  exact (div_lt_iff₀ hs).1 hlog |>.trans_eq (mul_comm _ _)

/-- Only the fine raw E and one raw Q family can contribute
nonsmooth raw links to the old bare row. Actual pull and
complement rows use copied/held source, hence raw list empty. -/
theorem actualRawCarryNoRawJan02(q:CC C):
    (actualOldCarryRead432 (n:=N.val) (R/step.L) tc rsel q).raw=∅:=by
  classical
  unfold actualOldCarryRead432 actualOldCoarseERead432
  split <;> split <;> simp [actualOldReadUnion432,actualOldCoarseFacePacket432,
    actualOldReadBiUnion432]

theorem actualRawMNoRawJan02(a:InputRow F B)(q:CC C):
    (actualOldMRead432 step R a q).raw=∅:=by cases a <;> rfl

theorem actualRawPullNoRawJan02(a:InputRow F B):
    (actualOldPullRead432 step R tc rsel a).raw=∅:=by
  classical
  unfold actualOldPullRead432 actualOldReadBiUnion432
  simp only [actualOldReadUnion432,actualRawMNoRawJan02,
    actualRawCarryNoRawJan02,Finset.union_empty]
  simp

end
end Step17Source.Occupied.Marked
