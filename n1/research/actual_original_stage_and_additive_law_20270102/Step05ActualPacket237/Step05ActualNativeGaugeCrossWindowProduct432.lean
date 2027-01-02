import Step05ActualNativeGaugeWindowTailPrice432
import Step05ActualNativeCrossPeriodProductCore432

/-! Common actual gauge-cell matrix multiplication with the genuine
native centered gauge window. The exterior mass is paid by the same
true weighted matrix entries and the physical distance margin. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
variable {N M N' M':ℕ+}
local instance :NeZero N.val:=⟨N.ne_zero⟩
local instance :NeZero M.val:=⟨M.ne_zero⟩
local instance :NeZero N'.val:=⟨N'.ne_zero⟩
local instance :NeZero M'.val:=⟨M'.ne_zero⟩
local instance :PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance :PseudoMetricSpace (NativeSite M'.val):=nativeCoarseMetric M'.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{hNM':N'.val=step.L*M'.val}
local notation "Y"=>RawTopOriginalGaugeSite432 N
local notation "Y'"=>RawTopOriginalGaugeSite432 N'
local notation "a"=>rawTopNativeFineGaugeAnchor432 N M step.L
local notation "a'"=>rawTopNativeFineGaugeAnchor432 N' M' step.L

theorem rawTopNativeActualGaugeCrossWindowProduct432(P:ℕ)(hn:2*P<M.val)(hm:2*P<M'.val)
    (A B:Matrix Y Y ℝ)(C D:Matrix Y' Y' ℝ)(ρ KA KB R E₁ E₂:ℝ)(hρ:0≤ρ)(hE₁:0≤E₁)(hE₂:0≤E₂)
    (hA:rawTopNativeRectCap432 a a ρ A KA)(hB:rawTopNativeRectCap432 a a ρ B KB)
    (hC:rawTopNativeRectCap432 a' a' ρ C KA)(hD:rawTopNativeRectCap432 a' a' ρ D KB)
    (x y:RawTopNativeGaugePhysicalWindow432 step.L P)
    (hx:dist (0:NativeSite M.val) (a (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn x))≤R)
    (hy:dist (0:NativeSite M'.val) (a' (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm y))≤R)
    (hLocalX:∀w:RawTopNativeGaugePhysicalWindow432 step.L P,
      |A (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn x) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn w)-
       C (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm x) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm w)|≤E₁)
    (hLocalY:∀w:RawTopNativeGaugePhysicalWindow432 step.L P,
      |B (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn w) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn y)-
       D (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm w) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm y)|≤E₂):
    |(A*B) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn x) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn y)-
     (C*D) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm x) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm y)|≤
      KB*(E₁+KA*Real.exp (-ρ*((P:ℝ)-R)))+KA*(E₂+KB*Real.exp (-ρ*((P:ℝ)-R))):=by
  classical
  let e:=rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn
  let f:=rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm
  let t₁:=KA*Real.exp (-ρ*((P:ℝ)-R))
  let t₂:=KB*Real.exp (-ρ*((P:ℝ)-R))
  have hA0:=rawTopNativeRectCapDowngrade432 a a ρ 0 hρ A KA hA
  have hB0:=rawTopNativeRectCapDowngrade432 a a ρ 0 hρ B KB hB
  have hC0:=rawTopNativeRectCapDowngrade432 a' a' ρ 0 hρ C KA hC
  have hD0:=rawTopNativeRectCapDowngrade432 a' a' ρ 0 hρ D KB hD
  have hTL:∀i∈(Finset.univ:Finset Y)\(Finset.univ.image e),|A (e x) i|≤t₁:=by
    intro i hi
    have hi':∀q:RawTopNativeGaugePhysicalWindow432 step.L P,e q≠i:=by
      intro q hq
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ q,hq⟩)
    exact (rawTopNativeActualGaugeWindowTailPrice432 (hNM:=hNM) P hn A ρ KA R hρ hA (e x) i hx hi').1
  have hTR:∀j∈(Finset.univ:Finset Y')\(Finset.univ.image f),|D j (f y)|≤t₂:=by
    intro j hj
    have hj':∀q:RawTopNativeGaugePhysicalWindow432 step.L P,f q≠j:=by
      intro q hq
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ q,hq⟩)
    exact (rawTopNativeActualGaugeWindowTailPrice432 (hNM:=hNM') P hm D ρ KB R hρ hD (f y) j hy hj').2
  exact rawTopNativeCrossWindowProductEntryPrice432 A B C D e f (e x) (e y) (f x) (f y)
    KA KB E₁ E₂ t₁ t₂
    (by simpa [rawTopNativeRectWeight432] using hB0.2.2 (e y))
    (by simpa [rawTopNativeRectWeight432] using hC0.2.1 (f x))
    (by simpa [rawTopNativeRectWeight432] using hA0.2.1 (e x))
    (by simpa [rawTopNativeRectWeight432] using hD0.2.2 (f y))
    hLocalX hLocalY hTL hTR hE₁ hE₂ (mul_nonneg hA.1 (Real.exp_nonneg _)) (mul_nonneg hD.1 (Real.exp_nonneg _))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualGaugeCrossWindowProduct432
