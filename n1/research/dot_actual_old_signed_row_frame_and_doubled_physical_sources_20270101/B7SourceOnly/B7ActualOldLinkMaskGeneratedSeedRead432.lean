import B7ActualOldSeedIncidentCandidateRead432
import B7ActualOldAffineColumnCompleteMaskDecisionRoster432

/-! Original generated seed roster directly supplies complete local
active/frozen decisions. The branch membership is fixed structural
data; no numerical profile threshold supersets. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C]
  [Fintype K][Fintype Flag][DecidableEq F][DecidableEq B]
  [DecidableEq C][DecidableEq K][DecidableEq Flag]
variable {step:ActualOrdinaryHistoryStep}
variable (X:Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (flag:Flag→NativeSite M.val)(r:ℝ)

def actualOldLinkMaskCompleteSeedLabels432(e:Link N.val):
    Finset (F⊕(B⊕Flag)):=
  (actualOldLinkMaskSeedQuerySites432 (step:=step) (M:=M) r e).biUnion
    (actualSeedIncidentCandidate432 X step.L flag)

theorem actualOldLinkMaskGeneratedSeedReadEq432
    (Sf Sf':Finset F)(Sn Sn':Finset B)(Bad Bad':Finset Flag)
    (tree tree':Link N.val→Bool)(e:Link N.val)
    (ht:tree e=tree' e)
    (hAgree:∀s∈actualOldLinkMaskCompleteSeedLabels432 (step:=step) X flag r e,
      s∈actualChosenSeeds Sf Sn Bad↔s∈actualChosenSeeds Sf' Sn' Bad'):
    actualFrozenLink (generatedSeedSites X step.L flag Sf Sn Bad) step.L r tree e=
      actualFrozenLink (generatedSeedSites X step.L flag Sf' Sn' Bad') step.L r tree' e ∧
    actualActiveLink (generatedSeedSites X step.L flag Sf Sn Bad) step.L r tree e=
      actualActiveLink (generatedSeedSites X step.L flag Sf' Sn' Bad') step.L r tree' e:=by
  apply actualOldLinkMasksCompleteLocalRead432 (step:=step) r
     (generatedSeedSites X step.L flag Sf Sn Bad)
     (generatedSeedSites X step.L flag Sf' Sn' Bad') tree tree' e ht
  intro y hy
  apply actualSeedPresenceReadEq432 X step.L flag Sf Sf' Sn Sn' Bad Bad' y
  intro s hs
  exact hAgree s (Finset.mem_biUnion.mpr ⟨y,hy,hs⟩)
end
end Step17Source.Occupied.Marked
