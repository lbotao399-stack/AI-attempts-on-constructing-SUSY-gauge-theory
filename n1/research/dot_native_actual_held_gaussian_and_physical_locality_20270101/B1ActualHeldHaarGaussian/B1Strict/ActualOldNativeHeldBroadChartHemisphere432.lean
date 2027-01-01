import ActualOldNativeActiveRelativeHeldRead432
import ActualOldNativeHeldProfileRegistration432
/-! True original broad-chart smallProfile ensures held active angle
lies in the actual positive hemisphere. This is the held coordinate
support only; no raw field support outside the chart is silently
discarded. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.Sprint19 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualChosenSeedSector851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
theorem actualOldNativeBroadChartRadiusSmall432 (χ:ℝ→ℝ)(a r:ℝ)
    (ha:0<a)(hr:0≤r)(hχ:∀s:ℝ,4≤s→χ s=0)
    (hn:smallProfile χ a r≠0):
    r<2*a:=by
  have h:(r/a)^2<4:=lt_of_not_ge fun hh=>hn (hχ _ hh)
  have h0:0≤r/a:=div_nonneg hr ha.le
  have h1:r/a<2:=by
    by_contra hh
    have hh0:2≤r/a:=le_of_not_gt hh
    nlinarith [sq_nonneg (r/a-2)]
  exact (div_lt_iff₀ ha).mp h1
variable {N M:ℕ+}
local instance b1BroadChartN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1BroadChartM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1BroadChartMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (tag:Site M.val→FrameOrder)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Iact"=>ActualOldOrdinaryActiveCol432 N M step.L sites r tree
local notation "Jact"=>NativeActiveLinkSlot432 N M step.L sites r tree
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "curryAct"=>actualOldNativeActiveColorCurry432 N M step.L sites r tree
local instance b1BroadChartEq : DecidableEq Iact:=Classical.decEq _
variable (A:Rows (Link N.val×Fin 3) R)(g:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
theorem actualOldNativeHeldBroadChartHemisphere432(χ:ℝ→ℝ)(a:ℝ)(ha:0<a)(hsmall:2*a<Real.pi/2)
    (hχ:∀s:ℝ,4≤s→χ s=0)
    (hn:∀e:Jact,smallProfile χ a (actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites r A g z e.val)≠0):
    curryAct ((Win).mean A+g•z)∈Set.univ.pi (fun _:Jact=>lieOpenBall):=by
  intro e _
  have hr:=actualOldNativeBroadChartRadiusSmall432 χ a _
    ha (actualOldNativeCanonicalHeldProfileRadiusNonneg432 step hNM tag sites r A g z e.val) hχ (hn e)
  have he:actualOldNativeCanonicalHeldProfileRadius432 step hNM tag sites r A g z e.val=
      actualOldNativePauliRadius432 (curryAct ((Win).mean A+g•z) e):=by
    unfold actualOldNativeCanonicalHeldProfileRadius432 actualOldNativePauliRadius432
    simp_rw [actualOldNativeActiveRelativeHeldCoordinate432 N M step.L sites r tree A g z e]
  rw [he,actualOldNativePauliRadiusRebind432] at hr
  exact hr.trans hsmall
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldBroadChartHemisphere432
