import Step05ActualNativePhysicalJetPolarPrice432
import Step05ActualNativeTensorZeroExtension432
import Step05ActualNativeJointAllBasis432
import Step05ActualNativeOriginalA0AllCellWeightedLimit432
import Step05ActualNativeRootPinAlgebra432

/-! The genuine stored fine color roster is the left inclusion of
the complete original fine/frame/coarse strike roster. Exact
diagonal and root/pin prices follow without an extra cardinal. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+)
local instance fineJointN:NeZero N.val:=⟨N.ne_zero⟩
local instance fineJointM:NeZero M.val:=⟨M.ne_zero⟩
local instance fineJointMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "W"=>RawTopNativeJointAllSlot432 N M
local instance :DecidableEq W:=Classical.decEq _
variable {R:Type}[Fintype R]{k:ℕ}

def rawTopNativeFineJointTensorEmbed432:S↪W:=⟨Sum.inl,Sum.inl_injective⟩

theorem rawTopNativeFineJointTensorRead432(T:R→(Fin k→S)→ℝ)(p:RawTopActualJointAllInput432 N M):
    rawTopNativeTensorPolynomial432 (rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M) T)
      (rawTopNativeJointAllRead432 N M p)=rawTopNativeTensorPolynomial432 T p.1:=by
  exact rawTopNativeTensorZeroExtendPolynomial432 (rawTopNativeFineJointTensorEmbed432 N M) T _

theorem rawTopNativeFineJointTensorRootPin432(L:ℕ)(r0:R→NativeSite M.val)(ρ:ℝ)
    (T:R→(Fin k→S)→ℝ)(B:ℝ)
    (h:rawTopNativeRootPinBound432 r0 (fun q:S=>nativeCenteredParent (m:=M.val) L q.1.1) ρ T B):
    rawTopNativeRootPinBound432 r0 (rawTopNativeJointAllAnchor432 (N:=N) (M:=M) L) ρ
      (rawTopNativeTensorZeroExtend432 (rawTopNativeFineJointTensorEmbed432 N M) T) B:=by
  let e:=rawTopNativeFineJointTensorEmbed432 N M
  let w:=rawTopNativeJointAllAnchor432 (N:=N) (M:=M) L
  refine ⟨h.1,?_,?_⟩
  · intro r
    rw [rawTopNativeTensorZeroExtendRootMass432]
    exact h.2.1 r
  · intro s i
    rcases i with i|i
    · change rawTopNativePinnedTensorMass432 r0 w ρ (rawTopNativeTensorZeroExtend432 e T) s (e i)≤B
      rw [rawTopNativeTensorZeroExtendPinnedMass432]
      exact h.2.2 s i
    · rw [rawTopNativeTensorZeroExtendPinnedOutside432 e T r0 w ρ s (.inr i) (fun q=>Sum.inl_ne_inr)]
      exact h.1
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineJointTensorRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineJointTensorRootPin432
