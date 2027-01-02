import ActualOldNativeAffineSignedT0LocalQLaw432
import ActualOldNativeRawWeakGaugeSelectedMask432
import ActualOldNativeRawGoodBondReadRoster432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
set_option maxHeartbeats 1700000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "AA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty BB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:Site M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order 0 δF δQ Cn
local notation "T" => actualOldNativeLiteralT0432 step.L step.J hNM order 0
variable (h:ActualOldNativeAffineChannel432)
/-- Actual weak bank in one physical proof gauge pays the original unsigned
successful masks, then the literal signed T0 predictor and the original
coarse parent gauge law. The two proof gauges need not agree. The only
physical reads used in the success test are the complete true raw roster. -/
theorem actualOldNativeSignedT0LocalQFromWeakReads432(U:Config N.val)
    (a a':Site M.val→AA)(b b':Link M.val→BB)(hδQ:δQ≤1)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (y:Site M.val)(i:Fin 4)(hOdd:step.L%2=1)
    (g0:Site N.val→SU2)(g:Site M.val→SU2)(K:ℕ)(δ:ℝ)(hδ:0≤δ)
    (hsmall:25*(K:ℝ)*δ<1)(hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hLK:step.L≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o ((T).lift j-(T).lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o ((T).lift i)).length≤K)
    (hRead:∀f∈actualOldNativeRawGoodBondReads432 G (actualOldNativeAffineSignedStored432 h (y,i)),
        chord (actualOldLocalGaugeField432 g0 U f)≤δ):
    actualOldLocalGaugeField432 g (actualOldNativeAffineSignedField432
      (rawPredictor432 G U a b hδQ) h) (y,i)=
    rawPredictor432 G (actualOldLocalGaugeField432 (fun x=>g (physicalParent step.L x))
      (actualOldNativeAffineSignedField432 U h)) a' b' hδQ (y,i):=by
  let e:=actualOldNativeAffineSignedStored432 h (y,i)
  have hs:=actualOldNativeRawWeakGaugeSelectedMask432 (hNM:=hNM) T
    (fun (_:Site M.val) (x:AA)=>x) (fun (_:Link M.val) (x:BB)=>x.val)
    (fun _=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
    g0 U a hδQ e K δ hδ hsmall hpassF hpassQ hδF hF hLK
    (fun y hy i j o=>hPLen i j o) (fun y hy i o=>hRLen i o)
    (fun z hz i j o f hf=>hRead f (actualOldNativeRawGoodBondPairReads432 G e z (by simpa using hz) i j o f hf))
    (fun z hz i o f hf=>hRead f (by
      unfold actualOldNativeRawGoodBondReads432
      apply Finset.mem_union_left
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact Finset.mem_union_left _ (actualOldNativeRawRootReadMem432 G _ i o f hf)
      · exact Finset.mem_union_right _ (actualOldNativeRawRootReadMem432 G _ i o f hf)))
    (fun j f hf=>hRead f (actualOldNativeRawGoodBondLineReads432 G e j f hf))
  refine actualOldNativeAffineSignedT0LocalQLaw432 (hNM:=hNM) order δF δQ Cn h
    U a a' b b' hδQ hδF hF y i hOdd ?_ hs.2.2 g
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · cases hh:h.2 i
    · simpa [actualOldNativeLiteralT0RawGeometry432,e,actualOldNativeAffineSignedStored432,hh,advance_retreat] using hs.2.1
    · simpa [actualOldNativeLiteralT0RawGeometry432,e,actualOldNativeAffineSignedStored432,hh] using hs.1
  · rw [actualOldNativeAffineSignedSiteAdvance432]
    cases hh:h.2 i
    · simpa [actualOldNativeLiteralT0RawGeometry432,e,actualOldNativeAffineSignedStored432,hh] using hs.1
    · simpa [actualOldNativeLiteralT0RawGeometry432,e,actualOldNativeAffineSignedStored432,hh] using hs.2.1
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedT0LocalQFromWeakReads432
