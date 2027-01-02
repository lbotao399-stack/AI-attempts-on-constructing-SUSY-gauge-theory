import ActualOldNativeRawWeakGaugeSelectedMask432
import ActualOldNativeRawGoodBondReadRoster432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualReplicaParent851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}[NeZero N.val][NeZero M.val]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
theorem actualOldNativeAnnularRawMaskFromRoster432
    (U:Config N.val)(a:Site M.val→TagA)(hδQ:δQ≤1)(e:Link M.val)(g:Site N.val→SU2)
    (K:ℕ)(α:ℝ)(hα:0≤α)(hsmall:25*(K:ℝ)*α<1)
    (hpassF:3*(K:ℝ)*α<δF)(hpassQ:(25*(K:ℝ)*α)^2/2<δQ)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)(hL:step.L≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hRead:∀f∈actualOldNativeRawGoodBondReads432 G e,
      chord (actualOldLocalGaugeField432 g U f)≤α):
    rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e:=by
  exact actualOldNativeRawWeakGaugeSelectedMask432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    g U a hδQ e K α hα hsmall hpassF hpassQ hδF hF hL
    (fun _ _ i j o=>hPLen i j o) (fun _ _ i o=>hRLen i o)
    (fun y hy i j o f hf=>hRead f (actualOldNativeRawGoodBondPairReads432 G e y (by simpa using hy) i j o f hf))
    (fun y hy i o f hf=>hRead f (by
      unfold actualOldNativeRawGoodBondReads432
      apply Finset.mem_union_left
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact Finset.mem_union_left _ (actualOldNativeRawRootReadMem432 G _ i o f hf)
      · exact Finset.mem_union_right _ (actualOldNativeRawRootReadMem432 G _ i o f hf)))
    (fun j f hf=>hRead f (actualOldNativeRawGoodBondLineReads432 G e j f hf))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRawMaskFromRoster432
