import ActualOldPhysicalPathJetReentry432
import OriginalActualNativeAdjointPathLipschitz851
import ActualOldFrameExpGauge432
import ActualOldDirectReferenceDQCore432
/-! The actual original gauge-rotated physical single direct column has
Lie-matrix L2 operator norm at most one on every physical stored link.
No dimension or period dependent norm price. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeAdjointPathLipschitz851
  XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (N:ℕ+)[NeZero N.val]

theorem actualOldPhysicalSingleLieBound432(q:ActualOldDirectCol432 N)(e:Link N.val):
    ‖actualOldPhysicalLieInput432 (actualOldDirectFrameInput432 N q) e‖≤1:=by
  by_cases he:e=q.1
  · subst e
    have he:actualOldPhysicalLieInput432 (actualOldDirectFrameInput432 N q) q.1=colorBasis q.2:=by
      unfold actualOldPhysicalLieInput432 actualFrameLie actualOldDirectFrameInput432
      rw [Finset.sum_eq_single q.2]
      · simp
      · intro d _ hd
        have hne:(q.1,d)≠q:=fun h=>hd (congrArg Prod.snd h)
        simp [hne]
      · simp
    rw [he,physicalColorBasisNorm]
  · have he':actualOldPhysicalLieInput432 (actualOldDirectFrameInput432 N q) e=0:=by
      unfold actualOldPhysicalLieInput432 actualFrameLie actualOldDirectFrameInput432
      apply Finset.sum_eq_zero
      intro d _
      have hne:(e,d)≠q:=fun h=>he (congrArg Prod.fst h)
      simp [hne]
    simp [he']

theorem actualOldPhysicalRotatedSingleLieBound432(g:Site N.val→SU2)(q:ActualOldDirectCol432 N)(e:Link N.val):
    ‖actualOldPhysicalLieInput432 (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) e‖≤1:=by
  unfold actualOldPhysicalLieInput432 actualOldFrameInputGauge432
  change ‖actualFrameLie (actualOldRootColorRotate432 (g e.1) (fun c=>actualOldDirectFrameInput432 N q (e,c)))‖≤1
  rw [actualOldFrameLieGauge432]
  calc
    _≤‖fundamental (g e.1)*actualFrameLie (fun c=>actualOldDirectFrameInput432 N q (e,c))‖*
        ‖fundamental ((g e.1)⁻¹)‖:=norm_mul_le _ _
    _≤(‖fundamental (g e.1)‖*‖actualFrameLie (fun c=>actualOldDirectFrameInput432 N q (e,c))‖)*
        ‖fundamental ((g e.1)⁻¹)‖:=mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _≤1:=by
      rw [fund_norm_one,fund_norm_one,one_mul,mul_one]
      exact actualOldPhysicalSingleLieBound432 N q e
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalRotatedSingleLieBound432
