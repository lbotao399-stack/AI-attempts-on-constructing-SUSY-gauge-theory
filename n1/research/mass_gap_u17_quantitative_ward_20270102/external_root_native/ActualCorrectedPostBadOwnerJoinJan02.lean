import ActualExplicitRepresentativeComponentRebindJan02
import B7ActualOldGammaFullOwnerRoster432
import OriginalActualGeneratedAffineMask851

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

theorem actualCorrectedPostHaloTouchOwnerJan02
    (i:Key)(hi:i∈c.val)(s:Seed)(x:NativeSite M.val)
    (hx:x∈originalFullSeedHalo851 sites r s)
    (hRead:x∈projectedDecoratedSupport N M L cutN (Read i)):
    (actualCorrectedSeedFullOwnerJan02 sites r s).val∈
      actualOldGammaFullOwners432 sites r mult Kset O L cutN read0 c:=by
  let o:=actualCorrectedSeedFullOwnerJan02 sites r s
  have hTouch:=actualOldGammaTouchFullOwner432 sites r mult Kset O L cutN read0 o i x
    ((actualOldGlobalFullOwnerHull_mem432 sites r _ x).mpr ⟨s,rfl,hx⟩) hRead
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

/-- No point in a genuine original H500 halo can occur in
the selected complete support of an owner-free class. -/
theorem actualCorrectedPostOwnerFreeNoHaloJan02
    (hfree:actualOldGammaFullOwners432 sites r mult Kset O L cutN read0 c=∅)
    (i:Key)(hi:i∈c.val)(x:NativeSite M.val)
    (hRead:x∈projectedDecoratedSupport N M L cutN (Read i))(s:Seed):
    x∉originalFullSeedHalo851 sites r s:=by
  intro hx
  have h:=actualCorrectedPostHaloTouchOwnerJan02 sites r mult Kset O L cutN read0 c i hi s x hx hRead
  simpa [hfree] using h

open XuGap.ActualGeneratedAffineMask851 XuGap.ActualFiniteSU2OverlapU01

/-- Exact original non-tree frozen predicate; both actual projected
endpoints must have been registered, not just the author root. -/
theorem actualCorrectedPostOwnerFreeNoFrozenJan02
    (hfree:actualOldGammaFullOwners432 sites r mult Kset O L cutN read0 c=∅)
    (i:Key)(hi:i∈c.val)(e:Link N.val)(tree:Link N.val→Bool)(hr:0≤r)
    (hleft:nativeCenteredParent (m:=M.val) L e.1∈
      projectedDecoratedSupport N M L cutN (Read i))
    (hright:nativeCenteredParent (m:=M.val) L (advance e.1 e.2)∈
      projectedDecoratedSupport N M L cutN (Read i)):
    actualFrozenLink sites L r tree e=false:=by
  classical
  by_contra! h
  simp only [actualFrozenLink,decide_eq_true_eq] at h
  obtain ⟨_,s,y,hy,hnear⟩:=h
  rcases hnear with hnear|hnear
  · apply actualCorrectedPostOwnerFreeNoHaloJan02 sites r mult Kset O L cutN read0 c hfree i hi _ hleft s
    unfold originalFullSeedHalo851
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,by linarith⟩
  · apply actualCorrectedPostOwnerFreeNoHaloJan02 sites r mult Kset O L cutN read0 c hfree i hi _ hright s
    unfold originalFullSeedHalo851
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,by linarith⟩

/-- Source-level exact declared union consequence. 'anchor' is the
actual nonempty projected adjacency read of the physical stored-link
decoder, not an arbitrary new graph vertex. -/
theorem actualCorrectedPostOwnerFreeOutsideDeclaredJan02
    {Stored:Type}[DecidableEq Stored]
    (declared:Seed→Finset Stored)(anchors:Stored→Finset (NativeSite M.val))
    (hPad:∀s e,e∈declared s→anchors e⊆originalFullSeedHalo851 sites r s)
    (hfree:actualOldGammaFullOwners432 sites r mult Kset O L cutN read0 c=∅)
    (i:Key)(hi:i∈c.val)(e:Stored)(x:NativeSite M.val)(hx:x∈anchors e)
    (hRead:x∈projectedDecoratedSupport N M L cutN (Read i)):
    e∉(Finset.univ:Finset Seed).biUnion declared:=by
  classical
  intro he
  obtain ⟨s,_,hs⟩:=Finset.mem_biUnion.mp he
  exact actualCorrectedPostOwnerFreeNoHaloJan02 sites r mult Kset O L cutN read0 c hfree i hi x hRead s
    (hPad s e hs hx)


end
end Step17Source.Occupied.Marked
