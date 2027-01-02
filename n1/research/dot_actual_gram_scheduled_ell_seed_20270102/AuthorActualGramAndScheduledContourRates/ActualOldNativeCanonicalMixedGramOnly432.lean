import ActualOldNativeCanonicalMixedGramSourceCore432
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

theorem actualOldNativeCanonicalMixedGramOnly432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
    (Φ:List Mark→Rows (ActualOldDirectCol432 N) (ActualOldNativeAllChannelInputRow432 N M))
    (P K:ℕ)(o:NativeSite M.val)(ρ δ B t:ℝ)
    (hρ:0≤ρ)(hδ:0<δ)(hB:0≤B)(ht:0≤t)(ht1:t≤1)
    (hRow:∀l:List Mark,l.length≤K→∀q:ActualOldNativeAllChannelInputRow432 N M,
      ∑x:ActualOldDirectCol432 N,actualOldNativeCanonicalPhysicalRowPrice432 N M step Φ P o (ρ+δ) l q x≤physicalCap B t l)
    (hCol:∀l:List Mark,l.length≤K→∀x:ActualOldDirectCol432 N,
      ∑q:ActualOldNativeAllChannelInputRow432 N M,actualOldNativeCanonicalPhysicalRowPrice432 N M step Φ P o (ρ+δ) l q x≤physicalCap B t l):
    let B1:=B*((P*K).factorial:ℝ)/δ^(P*K)*Real.exp δ
    let C:ℝ:=(2:ℝ)^K*(B1*B1)
    let win:=actualOldOrdinaryNativeWindows432 N M step.L sites r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)
    let d0:=actualOldNativeColumnDist432 N M step.L
    let tau0:=fun x:ActualOldDirectCol432 N=>actualOldNativeRootWeight432 o
      (actualOldNativePhysicalColumnAnchor432 N M step.L x) P
    ∀l:List Mark,l.length≤K→l≠[]→∀x:ActualOldDirectCol432 N,
      ∑y:ActualOldDirectCol432 N,weightAbs d0 ρ (mixedGram win Φ l) x y≤C*t*(tau0 x)^l.length:=by
  intro B1 C win d0 tau0
  let F0:List Mark→Rows (ActualOldDirectCol432 N) (ActualOldNativeAllChannelInputRow432 N M):=
    fun l=>⟨(Φ l).L,fun _=>0⟩
  have hf:∀l:List Mark,l.length≤K→∀q:ActualOldNativeAllChannelInputRow432 N M,
      |(F0 l).f q|/(actualOldNativeRootWeight432 o (actualOldNativeAllChannelRowAnchor432 N M step.L q) P)^l.length≤B*t:=by
    intro l hl q
    simp only [F0,abs_zero,zero_div]
    exact mul_nonneg hB ht
  have h:=actualOldNativeCanonicalMixedGramSourceCore432 (hNM:=hNM)
    sites r tag F0 P K o ρ δ B t hρ hδ hB ht ht1
    (fun l hl q=>hRow l hl q) (fun l hl p=>hCol l hl p) hf
  intro l hl hn x
  have he:mixedGram win F0 l=mixedGram win Φ l:=by
    rfl
  rw [←he]
  exact h.1 l hl hn x
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalMixedGramOnly432
