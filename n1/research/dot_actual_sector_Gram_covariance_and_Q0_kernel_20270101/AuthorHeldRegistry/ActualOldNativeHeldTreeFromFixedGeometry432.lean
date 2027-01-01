import ActualOldNativeRegisteredSeedRosterFixed432
import ActualOldNativeHeldTreeOneUnified432
/-! Actual registered seed geometry does not depend on held U.
A fixed original roster and exact canonical held raw field therefore
reenter the original sector tree and same generated seed geometry.
No assertion that the sector itself is nonzero. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (Ubar:Config N.val)(W Qbar:Config M.val)(cut:ℕ)
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
variable (sitesHeld:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))(r:ℝ)(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
variable {R:Type}[Fintype R]
variable (A:XuGap.Sprint19.Rows (ActualOldOrdinaryNativeCol432 N) R)(UF:Config N.val)
variable (gHeld:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sitesHeld r
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
theorem actualOldNativeHeldTreeFromFixedGeometry432
    (hSites:sitesHeld=generatedSeedSites (registeredOrdinaryInput S step row v Ubar Ubar W Qbar cut) step.L flag Sf Sn Bad)
    (U:Config N.val)(Q:Config M.val)
    (hCanonical:U=actualOldNativeCanonicalHeldRaw432 N M step hNM tag sitesHeld r A W UF gHeld z)
    (hM:1<M.val):
    generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad=sitesHeld ∧
      (∀f,actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag f=true→U f=1):=by
  constructor
  · rw [hSites]
    exact actualOldNativeRegisteredSeedRosterFixed432 S step row v U Ubar Ubar Ubar W Q W Qbar cut cut flag Sf Sn Bad
  · rw [hCanonical]
    exact actualOldNativeCanonicalHeldRawTreeOne432 N M step hNM tag sitesHeld r A W UF gHeld z hM
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldTreeFromFixedGeometry432
