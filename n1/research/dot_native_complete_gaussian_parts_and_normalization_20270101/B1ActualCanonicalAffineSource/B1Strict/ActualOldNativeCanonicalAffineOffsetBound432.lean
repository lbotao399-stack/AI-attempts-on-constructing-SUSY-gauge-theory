import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeFrozenLogProfileBound432
import ActualOldNativeFullSelectedSourceBound432
import ActualOldNativeSelectedPhysicalFloorFromGatedIdentityRows432
import ActualOldNativeSameBorelSelectedDQReentry432
import ActualOldNativePhysicalRowReadSupport432
import ActualOldBareHistoryDefinitionCore432
import ActualOldRegisteredOrdinaryInputCoreUnified432

/-! Native literal formula of the original old copied-field all-channel
affine producer. Same old corrected history, same registeredOrdinaryInput,
same Ubar, one weight √(1/384), actual physical signed column pull, original
right-trivial DQ, original pulled offset and frozen coordinate fold.
The signed geometry per h is an explicit original registration input.
The exact old Paper source-coimport/reindex remains separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance b1CanonicalAffineOffsetBoundN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1CanonicalAffineOffsetBoundM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1CanonicalAffineOffsetBoundNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance b1CanonicalAffineOffsetBoundMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "D"=>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "cd"=>row.cdfine
local notation "κ"=>step.κ


variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen

local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen

theorem actualOldNativeCanonicalFrozenVecBound432
    (hs:0<cfrozen*v.t)(hχ:∀x,0≤χfrozen x∧χfrozen x≤1)
    (hSupport:∀x,χfrozen x≠0→x≤2)(q:Col):
    |af q|≤2*(cfrozen*v.t):=by
  unfold actualOldNativeCanonicalFrozenVec432
  split_ifs
  · exact actualOldNativeFrozenLogProfileBound432 _ dchart cfrozen v.t χfrozen hs hχ hSupport q.2
  · simpa using mul_nonneg (by norm_num : 0≤(2:ℝ)) hs.le

theorem actualOldNativeCanonicalAffineOffsetBound432
    (B F:ℝ)(hB:0≤B)(hF:0≤F)
    (hs:0<cfrozen*v.t)(hχ:∀x,0≤χfrozen x∧χfrozen x≤1)
    (hSupport:∀x,χfrozen x≠0→x≤2)
    (hOffset:∀rr,|actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a b hδQ steps row v V cut rr|≤F)
    (hRow:∀a,∑q:Col,|(A).L a q|≤B)(rr:ActualOldNativeAllChannelInputRow432 N M):
    |(A).f rr|≤F+B*(2*(cfrozen*v.t)):=by
  have hT:0≤2*(cfrozen*v.t):=mul_nonneg (by norm_num : 0≤(2:ℝ)) hs.le
  have hFr(q:Col):|af q|≤2*(cfrozen*v.t):=by
    apply actualOldNativeCanonicalFrozenVecBound432 <;> assumption
  -- The same selector gates both (A).f and (A).L.
  let S:=match rr.2 with | .inl (f,_,_)=>sf rr.1 f | .inr (e,_)=>sb rr.1 e
  let off:=actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ steps row v V cut rr
  let raw:=actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ steps row v V cut rr
  have hf:(A).f rr=if S then off+∑q:Col,raw q*af q else 0:=rfl
  have hl(q:Col):(A).L rr q=if S then raw q else 0:=rfl
  by_cases h:S=true
  · rw [hf,if_pos h]
    have hRaw:∑q:Col,|raw q|≤B:=by
      have hh:=hRow rr
      simp only [hl,if_pos h] at hh
      exact hh
    calc
      _≤|off|+∑q:Col,|raw q*af q|:=le_trans (abs_add_le _ _) (add_le_add (le_refl |off|) (Finset.abs_sum_le_sum_abs ..))
      _≤F+∑q:Col,|raw q| *(2*(cfrozen*v.t)):=by
        apply add_le_add (hOffset rr)
        apply Finset.sum_le_sum
        intro q _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hFr q) (abs_nonneg _)
      _=F+(∑q:Col,|raw q|)*(2*(cfrozen*v.t)):=by rw [Finset.sum_mul]
      _≤_:=add_le_add (le_refl F) (mul_le_mul_of_nonneg_right hRaw hT)
  · rw [hf,if_neg h,abs_zero]
    exact add_nonneg hF (mul_nonneg hB hT)
theorem actualOldNativeCanonicalFullSourceBound432
    (B F:ℝ)(hB:0≤B)(hF:0≤F)
    (hs:0<cfrozen*v.t)(hχ:∀x,0≤χfrozen x∧χfrozen x≤1)
    (hSupport:∀x,χfrozen x≠0→x≤2)
    (hOffset:∀rr,|actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a b hδQ steps row v V cut rr|≤F)
    (hRow:∀a,∑q:Col,|(A).L a q|≤B)
    (hCol:∀q:Col,∑a:ActualOldNativeAllChannelInputRow432 N M,|(A).L a q|≤B)(q:Col):
    |fullSelectedSource Win A q|≤B*(F+B*(2*(cfrozen*v.t))):=by
  apply actualOldNativeFullSelectedSourceBound432 Win A B _ hB (add_nonneg hF (mul_nonneg hB (mul_nonneg (by norm_num : 0≤(2:ℝ)) hs.le))) hCol _ q
  intro rr
  apply actualOldNativeCanonicalAffineOffsetBound432 <;> assumption
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalFrozenVecBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAffineOffsetBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalFullSourceBound432
