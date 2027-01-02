import ActualOldNativeHeldTreeOneUnified432
import ActualOldNativeTreeRelativeFinePlaquettesComplete432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]

theorem actualOldNativeCanonicalHeldTreeAllReadsOne432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (A:Rows (Link N.val×Fin 3) R)(V:Config M.val)(UF:Config N.val)(g:ℝ)
    (z:ActualOldOrdinaryActiveCol432 N M step.L sites r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)(hM:1<M.val):
    ∀x:Site N.val,∀f∈actualRouteReads (actualOldNativeCenteredRoot432 step.L step.hL hNM x)
      (actualOldNativeRawLocalTreeRoute432 step.L tag x),
      actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites r A V UF g z f=1:=by
  exact actualOldNativeRawLocalTreeMaskReadsOne432 step.L step.hL hNM tag
    (actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites r A V UF g z)
    (actualOldNativeCanonicalHeldRawTreeOne432 N M step hNM tag sites r A V UF g z hM)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldTreeAllReadsOne432
