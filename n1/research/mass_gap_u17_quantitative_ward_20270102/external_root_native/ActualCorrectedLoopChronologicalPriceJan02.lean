import ActualExplicitClassicalGaugeCarrierJan02
import B7ActualOldWilsonLoopChronological432
import ActualOldNativeCenteredForest432
import ActualOccupiedCenteredCellCoordinateChart432

/-! Concrete same-history C2 producer for explicit corrected class.
No independent loop coefficient callback. The actual native
centered forest gives an admitted ideal mesh tree; its rooted
Paper coordinate equivalence and analytic full determinant
chart invariance are the physical receipts. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
local instance (n:ℕ+) : NeZero n.val := ⟨n.ne_zero⟩

def actualExplicitLoopMeshForestJan02
    (s:ActualFlagshipBareRectStage432)(i:ℕ):
    ActualAuxiliaryForestPaths (s.meshes.fine i).val := by
  let N:=s.meshes.fine i
  let M:=s.meshes.coarse i
  letI : NeZero N.val := ⟨N.ne_zero⟩
  letI : NeZero M.val := ⟨M.ne_zero⟩
  exact actualOldNativeAuxiliaryForest432 s.step.L s.step.hL
    (s.meshes.scale i)
    (fun x:Site M.val=>s.meshes.order i
      (actualCenteredCoarseCoord M (s.meshes.cutC i)
        (siteEquiv M (s.meshes.cutC i) x)))

def actualExplicitLoopStageJan02
    (s:ActualFlagshipBareRectStage432):ActualOldLoopStage432 where
  classical:=s
  tree i:=actualStationaryTreeFromNative s.step.L (s.meshes.cutF i)
    (actualExplicitLoopMeshForestJan02 s i)

theorem actualExplicitLoopStageClassicalJan02
    (s:ActualFlagshipBareRectStage432):
    (actualExplicitLoopStageJan02 s).classical=s:=rfl

def actualExplicitLoopStageListJan02
    (before:List ActualFlagshipBareRectStage432):
    {ls:List ActualOldLoopStage432//ls.map ActualOldLoopStage432.classical=before}:=
  ⟨before.map actualExplicitLoopStageJan02,by
    rw [List.map_map]
    simpa [Function.comp_def,actualExplicitLoopStageJan02]⟩

variable {N M:ℕ+}{Read I:Type}
  [Fintype I][Nonempty I][DecidableEq I]
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read I)

def actualExplicitLoopStateJan02:ActualOldWilsonLoopChronologicalState432:=
  actualOldWilsonLoopChronological432 S.topRow S.topMeshes
    (actualExplicitLoopStageListJan02 S.before).val

theorem actualExplicitLoopSameClassicalJan02:
    (actualExplicitLoopStateJan02 S).classical=
      actualFlagshipBareRectWilsonChronological432 S.topRow S.topMeshes S.before:=by
  unfold actualExplicitLoopStateJan02
  rw [actualOldWilsonLoopClassicalAgreement432,
    (actualExplicitLoopStageListJan02 S.before).property]

abbrev ExplicitLoopKeyJan02 (N:ℕ+):=
  ActualOldLoopC2CoverKey432 N × ActualStationaryHChannel

def actualExplicitLoopRecordJan02(k:ExplicitLoopKeyJan02 N):ActualOldLoopC2Record432 N:=
  actualOldLoopPriorFromLifted432 (actualExplicitLoopStateJan02 S).loop k

/-- Price on actual measured complete H-normalized record, already
lifted and symmetrized by the exact loop chronological fold. -/
def actualExplicitLoopCompactPriceJan02(k:ExplicitLoopKeyJan02 N):ℝ:=
  3*|(actualExplicitLoopRecordJan02 S k).coeff|

theorem actualExplicitLoopCompactBoundJan02
    (k:ExplicitLoopKeyJan02 N)(U:Paper.GaugeField N)
    (h : ∀j:Fin 2,∀c:Fin 3,
      ‖actualStationaryBasedValue U (actualExplicitLoopRecordJan02 S k).root
        (actualOldLoopC2Based432 (actualExplicitLoopRecordJan02 S k) j) c‖≤1):
    ‖actualOldLoopC2Value432 (actualExplicitLoopRecordJan02 S k) U‖≤
      actualExplicitLoopCompactPriceJan02 S k:=by
  unfold actualOldLoopC2Value432 actualExplicitLoopCompactPriceJan02
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)).trans
  calc
    _ ≤ |(actualExplicitLoopRecordJan02 S k).coeff| * ∑ c:Fin 3,(1:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Finset.sum_le_sum
      intro c _
      rw [norm_mul]
      exact mul_le_one₀ (h 0 c) (norm_nonneg _) (h 1 c)
    _ = _ := by simp; ring

end
end Step17Source.Occupied.Marked
