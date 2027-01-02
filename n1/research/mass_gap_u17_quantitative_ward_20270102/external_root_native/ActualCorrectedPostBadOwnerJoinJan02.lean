import ActualExplicitRepresentativeComponentRebindJan02
import B7ActualOldGammaFullOwnerRoster432

/-! Actual original mandatory owner B join for output Bad
decision read of a selected long post role, without multiplying
a new numerical good indicator. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualOrdinaryProjectedComponentWindow851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
local notation "Bset"=>actualOldGlobalFullOwnerRoster432 sites r

def actualCorrectedSeedFullOwnerJan02(s:Seed):Bset:=
  ⟨originalFullSeedOwner851 sites r s,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩⟩

theorem actualCorrectedSeedSiteInWholeOwnerJan02(s:Seed)(x:NativeSite M.val)
    (hx:x∈sites s)(hr:0≤r):
    x∈actualOldGlobalFullOwnerHull432 sites r (actualCorrectedSeedFullOwnerJan02 sites r s).val:=by
  apply (actualOldGlobalFullOwnerHull_mem432 sites r _ x).mpr
  refine ⟨s,rfl,?_⟩
  unfold originalFullSeedHalo851
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,x,hx,by rw [dist_self];positivity⟩

variable {K Optional E:Type}[DecidableEq K][DecidableEq Optional][Fintype E][DecidableEq E]
variable (mult:E→ℕ)(Kset:Finset K)(O:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (read0:Key→ActualOrdinaryDecoratedRead N.val M.val)
local notation "Read"=>actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Kset O cutN read0
variable (c:ActualPhysicalComponent N M L cutN Bank Read)

/-- If the true actual long/failed query reaches a selected seed
site, its component contains that exact full mandatory B owner. -/
theorem actualCorrectedPostSeedTouchOwnerJan02
    (i:Key)(hi:i∈c.val)(s:Seed)(x:NativeSite M.val)
    (hx:x∈sites s)(hRead:x∈projectedDecoratedSupport N M L cutN (Read i))(hr:0≤r):
    (actualCorrectedSeedFullOwnerJan02 sites r s).val∈
      actualOldGammaFullOwners432 sites r mult Kset O L cutN read0 c:=by
  let o:=actualCorrectedSeedFullOwnerJan02 sites r s
  have hTouch:=actualOldGammaTouchFullOwner432 sites r mult Kset O L cutN read0 o i x
    (actualCorrectedSeedSiteInWholeOwnerJan02 sites r s x hx hr) hRead
  obtain ⟨u,hu⟩:=
    (actualSelectedGasComponentFamily_mem N M L cutN Bank Read c.val).mp c.property
  have hI:actualPhysicalComponentOf N M L cutN Bank Read i=c:=by
    apply Subtype.ext
    exact (actualSelectedGasComponent_eq N M L cutN Bank Read _ _
      (SimpleGraph.Reachable.symm ((actualSelectedGasComponent_mem N M L cutN Bank Read u _).mp
        (hu ▸ hi)))).trans hu.symm
  apply (actualOldGammaFullOwnerUnique432 sites r mult Kset O L cutN read0 c o).mpr
  exact hTouch.symm.trans hI

/-- A regular owner-free class has no true selected seed on any
registered physical projected query. Bad-face clearance then
uses the original actual RawBadSeed lemma in the master. -/
theorem actualCorrectedPostOwnerFreeNoSeedJan02
    (hfree:actualOldGammaFullOwners432 sites r mult Kset O L cutN read0 c=∅)
    (i:Key)(hi:i∈c.val)(x:NativeSite M.val)
    (hRead:x∈projectedDecoratedSupport N M L cutN (Read i))(hr:0≤r):
    ∀s:Seed,x∉sites s:=by
  intro s hs
  have h:=actualCorrectedPostSeedTouchOwnerJan02 sites r mult Kset O L cutN read0 c i hi s x hs hRead hr
  simpa [hfree] using h

end
end Step17Source.Occupied.Marked
