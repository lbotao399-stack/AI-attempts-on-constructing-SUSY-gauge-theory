import OriginalActualAllFlaggedOwnerCoverage851
import OriginalActualGeneratedSeedGeometry851

/-! Literal original (7.3) Bad(V) incidence (all four corners of every
physical output face above tc), independent of orientation basepoint.
The selected sector's actual Bad roster is required to match this
physical table. Each output face above tc therefore has its actual
basepoint flag seed in the same chosen packing. First compound and
ordinary site maps agree on these output flags. Source only. -/
namespace XuGap.ActualOutputBadMagnitudeCoverage851
open ActualFiniteSU2OverlapU01 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualGeneratedSeedGeometry851 ActualChosenSeedSector851 ActualOwnerAllFlaggedMagnitude851
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C] {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def outputFaceIncident (q:C):Finset (NativeSite m):=
  {toNativeSite (X.cx q),toNativeSite (advance (X.cx q) (X.cμ q)),
   toNativeSite (advance (X.cx q) (X.cν q)),
   toNativeSite (advance (advance (X.cx q) (X.cμ q)) (X.cν q))}

def actualOutputBadSites :Finset (NativeSite m):=
  (flaggedOutputSet X Finset.univ).biUnion (outputFaceIncident X)

theorem actualFlaggedFaceBaseInBad (q:C)(hq:X.tc<chord (X.coarseGroup q)):
    toNativeSite (X.cx q)∈actualOutputBadSites X:=by
  classical
  unfold actualOutputBadSites
  apply Finset.mem_biUnion.mpr
  exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,by simp [outputFaceIncident]⟩

theorem actualOutputFlagChosenCoverage (Sf:Finset F)(Sn:Finset B)
    (Bad:Finset (NativeSite m))(hBad:Bad=actualOutputBadSites X)
    (sites:actualChosenSeeds Sf Sn Bad→Finset (NativeSite m))
    (hFlag:∀s:actualChosenSeeds Sf Sn Bad,∀x:NativeSite m,
      s.val=Sum.inr (Sum.inr x)→sites s={x})
    (q:C)(hq:X.tc<chord (X.coarseGroup q)):
    ∃s:actualChosenSeeds Sf Sn Bad,toNativeSite (X.cx q)∈sites s:=by
  classical
  let x:=toNativeSite (X.cx q)
  have hx:x∈Bad:=by rw [hBad]; exact actualFlaggedFaceBaseInBad X q hq
  let s:actualChosenSeeds Sf Sn Bad:=⟨Sum.inr (Sum.inr x),by simp [actualChosenSeeds,hx]⟩
  exact ⟨s,by rw [hFlag s x rfl]; simp [x]⟩

end
end XuGap.ActualOutputBadMagnitudeCoverage851
#print axioms XuGap.ActualOutputBadMagnitudeCoverage851.actualFlaggedFaceBaseInBad
#print axioms XuGap.ActualOutputBadMagnitudeCoverage851.actualOutputFlagChosenCoverage
