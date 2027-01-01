import ActualOldNativeFlatSignedColumnColorScalar432
import ActualOldNativeSameTagEmptyFlatGram432
/-! The actual original same-tag flat selected A.L is scalar in
color on each physical row, including the full contour ell*DF
channel, all H signed rows and actual color-blind selector. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "H"=>ActualOldNativeAffineChannel432
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "R" => actualOldNativeAllChannelRawL432 (hNM:=hNM) T (1:Config M.val) axialDecode member decode
  δF δQ Cn a b hδQ steps row v (1:Config M.val) cut

theorem actualOldNativeFlatRawFineRowColorScalar432
    (h:H)(f:RegisteredFace N.val)(i:Fin 2)(c d:Fin 3)(q:Link N.val):
    R (h,.inl (f,i,c)) (q,d)=(if c=d then 1 else 0)*R (h,.inl (f,i,0)) (q,0):=by
  unfold actualOldNativeAllChannelRawL432
  dsimp only
  by_cases hi:i=0
  · simp only [hi,if_true,actualOldNativeFlatAllChannelPhysicalDFScalar432]
    by_cases hc:c=d <;> simp [hc]
  · simp only [hi,if_false,actualOldNativeAllChannelCopiedInput432,registeredOrdinaryInput,
      actualOldNativeFlatSignedCopiedField432,actualOldNativeFlatCanonicalCoefficientColor432,
      actualOldNativeFlatAllChannelPhysicalDFScalar432,Fintype.sum_prod_type]
    by_cases hc:c=d
    · subst d
      simp [ite_mul,mul_ite,eq_comm,mul_assoc]
    · simp [ite_mul,mul_ite,eq_comm,hc,mul_assoc]

theorem actualOldNativeFlatRawNoiseRowColorScalar432
    (h:H)(e:Link M.val)(c d:Fin 3)(q:Link N.val):
    R (h,.inr (e,c)) (q,d)=(if c=d then 1 else 0)*R (h,.inr (e,0)) (q,0):=by
  unfold actualOldNativeAllChannelRawL432
  dsimp only
  simp only [actualOldNativeFlatAllChannelPhysicalDQScalar432]
  by_cases hc:c=d <;> simp [hc]

variable (tag:Site M.val→FrameOrder)(r:ℝ)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A"=>actualOldNativeSameTagEmptyFlatRows432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut tag r dchart cfrozen χfrozen
theorem actualOldNativeFlatSelectedFineRowColorScalar432
    (h:H)(f:RegisteredFace N.val)(i:Fin 2)(c d:Fin 3)(q:Link N.val):
    (A).L (h,.inl (f,i,c)) (q,d)=(if c=d then 1 else 0)*(A).L (h,.inl (f,i,0)) (q,0):=by
  unfold actualOldNativeSameTagEmptyFlatRows432 actualOldNativeAllChannelCanonicalSelectedRows432 actualOldNativeAllChannelSelectedAffineRows432
  dsimp only
  rw [actualOldNativeFlatRawFineRowColorScalar432]
  split <;> simp
theorem actualOldNativeFlatSelectedNoiseRowColorScalar432
    (h:H)(e:Link M.val)(c d:Fin 3)(q:Link N.val):
    (A).L (h,.inr (e,c)) (q,d)=(if c=d then 1 else 0)*(A).L (h,.inr (e,0)) (q,0):=by
  unfold actualOldNativeSameTagEmptyFlatRows432 actualOldNativeAllChannelCanonicalSelectedRows432 actualOldNativeAllChannelSelectedAffineRows432
  dsimp only
  rw [actualOldNativeFlatRawNoiseRowColorScalar432]
  split <;> simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatRawFineRowColorScalar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatRawNoiseRowColorScalar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatSelectedFineRowColorScalar432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatSelectedNoiseRowColorScalar432
