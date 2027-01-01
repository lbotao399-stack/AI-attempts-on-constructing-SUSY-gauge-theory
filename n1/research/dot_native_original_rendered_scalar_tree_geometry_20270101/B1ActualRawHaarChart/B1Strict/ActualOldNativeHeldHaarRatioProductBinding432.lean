import ActualOldNativeHeldBroadChartHemisphere432
import ActualOldNativeOwnerProfileHaarFactorSplit432
/-! Exact same original held profile Haar product equals the product
of true active chart ratios used by the exact finite Haar change.
The rho profile factor remains in the pre-Haar physical integrand. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.Sprint19 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b1HaarProdBindN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HaarProdBindM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HaarProdBindMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (tag:Site M.val→FrameOrder)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Iact"=>ActualOldOrdinaryActiveCol432 N M step.L sites r tree
local notation "Jact"=>NativeActiveLinkSlot432 N M step.L sites r tree
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "curryAct"=>actualOldNativeActiveColorCurry432 N M step.L sites r tree
local instance b1HaarProdBindEq : DecidableEq Iact:=Classical.decEq _
variable (A:Rows (Link N.val×Fin 3) R)(g:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
local notation "rlink"=>actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites r A g z
theorem actualOldNativeHeldHaarRatioProductBinding432:
    (∏e:Link N.val,if actualActiveLink sites step.L r tree e then
      (actualOldNativeOwnerHaarSincRatio432 (rlink e):ℂ) else 1)=
    ∏e:Jact,(actualOldNativeOwnerHaarSincRatio432
      (actualOldNativePauliRadius432 (curryAct ((Win).mean A+g•z) e)):ℂ):=by
  classical
  calc
    _=∏e∈actualOldNativeActiveLinks432 N M step.L sites r tree,
        (actualOldNativeOwnerHaarSincRatio432 (rlink e):ℂ):=by
      unfold actualOldNativeActiveLinks432
      rw [Finset.prod_filter]
    _=∏e:Jact,(actualOldNativeOwnerHaarSincRatio432 (rlink e.val):ℂ):=
      Finset.prod_subtype _ (by simp) _
    _=_:=by
      apply Finset.prod_congr rfl
      intro e _
      congr 2
      unfold actualOldNativeCanonicalHeldProfileRadius432 actualOldNativePauliRadius432
      simp_rw [actualOldNativeActiveRelativeHeldCoordinate432 N M step.L sites r tree A g z e]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldHaarRatioProductBinding432
