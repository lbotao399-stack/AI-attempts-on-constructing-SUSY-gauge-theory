import ActualOldNativeMixedFiniteRowsNormalizedPrice432
import ActualOldNativeCanonicalAGOrderedRows432
import ActualOldNativeOrderedGramAnchorRegistration432
/-! Exact original canonical anchor/metric receiver. Named literal
price function separates the physical type elaboration from the
already strict finite order normalization algebra. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFullGramWeighted851 XuGap.ActualPrincipalPathPower851 XuGap.Sprint19
  XuGap.OriginalActualMixedPhysicalRows432 XuGap.OriginalActualMixedPhysicalRowsFixedOrder432
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {Seed:Type}[Fintype Seed]
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Mark:Type}

def actualOldNativeCanonicalPhysicalRowPrice432
    (N M:ℕ+)[NeZero N.val][NeZero M.val](step:ActualOrdinaryHistoryStep)
    (F:List Mark→Rows (ActualOldDirectCol432 N) (ActualOldNativeAllChannelInputRow432 N M))
    (P:ℕ)(o:NativeSite M.val)(γ:ℝ)(l:List Mark)
    (q:ActualOldNativeAllChannelInputRow432 N M)(x:ActualOldDirectCol432 N):ℝ:=
  letI : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
  |(F l).L q x| /
    (actualOldNativeRootWeight432 o (actualOldNativeAllChannelRowAnchor432 N M step.L q) P)^l.length *
    Real.exp (γ*dist (actualOldNativeAllChannelRowAnchor432 N M step.L q)
      (actualOldNativePhysicalColumnAnchor432 N M step.L x))

theorem actualOldNativeCanonicalMixedGramSourceCore432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
    (Φ:List Mark→Rows (ActualOldDirectCol432 N) (ActualOldNativeAllChannelInputRow432 N M))
    (P K:ℕ)(o:NativeSite M.val)(ρ δ B t:ℝ)
    (hρ:0≤ρ)(hδ:0<δ)(hB:0≤B)(ht:0≤t)(ht1:t≤1)
    (hRow:∀l:List Mark,l.length≤K→∀q:ActualOldNativeAllChannelInputRow432 N M,
      ∑x:ActualOldDirectCol432 N,actualOldNativeCanonicalPhysicalRowPrice432 N M step Φ P o (ρ+δ) l q x≤physicalCap B t l)
    (hCol:∀l:List Mark,l.length≤K→∀x:ActualOldDirectCol432 N,
      ∑q:ActualOldNativeAllChannelInputRow432 N M,actualOldNativeCanonicalPhysicalRowPrice432 N M step Φ P o (ρ+δ) l q x≤physicalCap B t l)
    (hf:∀l:List Mark,l.length≤K→∀q:ActualOldNativeAllChannelInputRow432 N M,
      |(Φ l).f q|/(actualOldNativeRootWeight432 o (actualOldNativeAllChannelRowAnchor432 N M step.L q) P)^l.length≤B*t):
    let B1:=B*((P*K).factorial:ℝ)/δ^(P*K)*Real.exp δ
    let C:ℝ:=(2:ℝ)^K*(B1*B1)
    let win:=actualOldOrdinaryNativeWindows432 N M step.L sites r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)
    let d0:=actualOldNativeColumnDist432 N M step.L
    let tau0:=fun x:ActualOldDirectCol432 N=>actualOldNativeRootWeight432 o
      (actualOldNativePhysicalColumnAnchor432 N M step.L x) P
    (∀l:List Mark,l.length≤K→l≠[]→∀x:ActualOldDirectCol432 N,
      ∑y:ActualOldDirectCol432 N,weightAbs d0 ρ (mixedGram win Φ l) x y≤C*t*(tau0 x)^l.length)∧
    (∀l:List Mark,l.length≤K→∀x:ActualOldDirectCol432 N,
      |mixedSource win Φ l x|≤C*t*(tau0 x)^l.length):=by
  intro B1 C win d0 tau0
  let a0:=actualOldNativeOrderedGramRowAnchor432 step hNM
  let ar:=actualOldNativeAllChannelRowAnchor432 N M step.L
  let ap:=actualOldNativePhysicalColumnAnchor432 N M step.L
  have hτG(p:ActualOldDirectCol432 N):0<tau0 p:=by
    unfold tau0 actualOldNativeRootWeight432
    positivity
  have hτEq(q:ActualOldNativeAllChannelInputRow432 N M):
      tau0 (a0 q)=actualOldNativeRootWeight432 o (ar q) P:=by
    change actualOldNativeRootWeight432 o (ap (a0 q)) P=actualOldNativeRootWeight432 o (ar q) P
    unfold ap a0 ar
    rw [actualOldNativeOrderedGramRowAnchorParent432 step hNM]
  have hd0(x y:ActualOldDirectCol432 N):0≤d0 x y:=by
    unfold d0 actualOldNativeColumnDist432
    exact dist_nonneg
  have htri0(x y:ActualOldDirectCol432 N)(q:ActualOldNativeAllChannelInputRow432 N M):
      d0 x y≤d0 (a0 q) x+d0 (a0 q) y:=by
    unfold d0 actualOldNativeColumnDist432
    have hh:=dist_triangle (nativeCenteredParent (m:=M.val) step.L x.1.1)
      (nativeCenteredParent (m:=M.val) step.L (a0 q).1.1)
      (nativeCenteredParent (m:=M.val) step.L y.1.1)
    rw [dist_comm (nativeCenteredParent (m:=M.val) step.L x.1.1)
      (nativeCenteredParent (m:=M.val) step.L (a0 q).1.1)] at hh
    exact hh
  have htransfer(l:List Mark)(hl:l.length≤K)(q:ActualOldNativeAllChannelInputRow432 N M)(p:ActualOldDirectCol432 N):
      tau0 (a0 q)^l.length≤tau0 p^l.length*(1+d0 (a0 q) p)^(P*K):=by
    rw [hτEq]
    change actualOldNativeRootWeight432 o (ar q) P^l.length≤
      actualOldNativeRootWeight432 o (ap p) P^l.length*(1+actualOldNativeColumnDist432 N M step.L (a0 q) p)^(P*K)
    rw [actualOldNativeOrderedGramRowAnchorDist432 step hNM]
    have hh:=actualOldNativePhysicalRootTransferFull432 o (ap p) (ar q) P K l.length hl
    simpa only [dist_comm (ap p) (ar q)] using hh
  have hprice(l:List Mark)(q:ActualOldNativeAllChannelInputRow432 N M)(p:ActualOldDirectCol432 N):
      actualMixedWeightedRowPrice432 Φ a0 d0 tau0 (ρ+δ) l q p=
        actualOldNativeCanonicalPhysicalRowPrice432 N M step Φ P o (ρ+δ) l q p:=by
    unfold actualMixedWeightedRowPrice432 actualOldNativeCanonicalPhysicalRowPrice432
    rw [hτEq]
    change |(Φ l).L q p|/(actualOldNativeRootWeight432 o (ar q) P)^l.length*
      Real.exp ((ρ+δ)*actualOldNativeColumnDist432 N M step.L (a0 q) p)=_
    rw [actualOldNativeOrderedGramRowAnchorDist432 step hNM]
  exact actualMixedFiniteRowsNormalizedPrice432 win Φ a0 d0 tau0 K (P*K) ρ δ B t
    hρ hδ hB ht ht1 hτG hd0 htri0 htransfer
    (fun l hl q=>by simpa only [hprice] using hRow l hl q)
    (fun l hl p=>by simpa only [hprice] using hCol l hl p)
    (fun l hl q=>by simpa only [hτEq] using hf l hl q)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalPhysicalRowPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalMixedGramSourceCore432
