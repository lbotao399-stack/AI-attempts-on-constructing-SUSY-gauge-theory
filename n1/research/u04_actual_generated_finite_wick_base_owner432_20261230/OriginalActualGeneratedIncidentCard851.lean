import OriginalActualGeneratedSeedGeometry851
import Mathlib.Tactic

/-! Literal per-owner ancillary physical roster count. Every chosen
seed has ≤4 incident coarse vertices, one owner fiber. All physical
coarse sites are in its genuine union of native balls. Fine links
and determinant color slots count through the exact centered digit,
and shared predictor likelihood tag is one frame/one oriented bond. -/
namespace XuGap.ActualOwnerAncillaryCount851
open ActualGeneratedSeedGeometry851 ActualNativeFaceSelectorBall851
 ActualPhysicalRowPriceBinding851 ActualChosenSeedSector851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq B] [DecidableEq C] [DecidableEq Flag] in
theorem actualGeneratedIncidentCard (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (s:actualChosenSeeds Sf Sn Bad):
    (generatedSeedSites X L flag Sf Sn Bad s).card≤4:=by
  classical
  unfold generatedSeedSites
  cases s.val with
  | inl p=>
    simp only [Sum.elim_inl,physicalFineIncident]
    have h1:=Finset.card_insert_le
      (a:=nativeCenteredParent (m:=m) L (X.fx p))
      (s:={nativeCenteredParent (m:=m) L (ActualFiniteSU2OverlapU01.advance (X.fx p) (X.fμ p)),
        nativeCenteredParent (m:=m) L (ActualFiniteSU2OverlapU01.advance (X.fx p) (X.fν p)),
        nativeCenteredParent (m:=m) L (ActualFiniteSU2OverlapU01.advance (ActualFiniteSU2OverlapU01.advance (X.fx p) (X.fμ p)) (X.fν p))})
    apply h1.trans
    apply Nat.succ_le_succ
    exact (Finset.card_insert_le _ _).trans (by
      apply Nat.succ_le_succ
      exact (Finset.card_insert_le _ _).trans (by simp))
  | inr q=>
    cases q with
    | inl b=>
      simp only [Sum.elim_inr,Sum.elim_inl,physicalNoiseIncident]
      exact (Finset.card_insert_le _ _).trans (by simp)
    | inr f=>simp

end
end XuGap.ActualOwnerAncillaryCount851
#print axioms XuGap.ActualOwnerAncillaryCount851.actualGeneratedIncidentCard
