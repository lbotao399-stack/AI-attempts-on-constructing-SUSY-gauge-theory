import ActualLemma11DirectSelectionCompatibility432
import OriginalActualOutputBadMagnitudeCoverage851
import OriginalActualSeedOwnerCardinality851

/-! Literal actual required B seed-owner roster and output flag record,
plus original K fine-flag incidence before projection. No new arbitrary
flag set per component. Incidence is derived on INTACT partition, retained
as structural compatibility after optional expansion. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualSeedOwnerCardinality851 XuGap.NativeSchwartz
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOutputBadMagnitudeCoverage851
open scoped BigOperators
variable {F B C K : Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

/-- Actual four physical fine sites BEFORE hard2/ordinary projection. -/
def actualOriginalFineFaceIncident (p:F):Finset (NativeSite n):=
  {toNativeSite (X.fx p),toNativeSite (advance (X.fx p) (X.fμ p)),
   toNativeSite (advance (X.fx p) (X.fν p)),
   toNativeSite (advance (advance (X.fx p) (X.fμ p)) (X.fν p))}

def actualOriginalStrongFineFace:Finset F:=by
  classical
  exact Finset.univ.filter (fun p=>X.t<chord (X.fineGroup p))

def actualOriginalFineBadSites:Finset (NativeSite n):=
  (actualOriginalStrongFineFace X).biUnion (actualOriginalFineFaceIncident X)

/-- Pointwise intact product receipt PAID by the existing exact strong
default impossibility. If K's own recorded flag test is true and the
intact selected profile product is nonzero, every recorded fine flag
has a literal incident selected nondefault face. This is not asserted
for an expanded term after dropping that default. -/
theorem actualOriginalKFlagIncidentSelected
    (Sf:Finset F)(χ:ℝ→ℝ)(δ:ℝ)(hδ:0<δ)(ht:0<X.t)(hδt:2*δ≤1)
    (hχ:∀z,4≤z→χ z=0)
    (hIntact:∀p,p∉Sf→smallProfile χ (δ*X.t) (chord (X.fineGroup p))≠0)
    (XK DK:Finset (NativeSite n))(hK:DK=actualOriginalFineBadSites X∩XK)
    (x:NativeSite n)(hx:x∈DK):
    ∃p∈Sf,x∈actualOriginalFineFaceIncident X p:=by
  classical
  have hb:x∈actualOriginalFineBadSites X:=(Finset.mem_inter.mp (hK ▸ hx)).1
  obtain ⟨p,hp,hi⟩:=Finset.mem_biUnion.mp hb
  have hs:X.t<chord (X.fineGroup p):=(Finset.mem_filter.mp hp).2
  refine ⟨p,?_,hi⟩
  by_contra hn
  exact hIntact p hn (actualStrongMandatory χ δ X.t _ hδ ht hδt hχ hs)

/-- The per-default premise above is supplied directly by the
literal intact product over unselected physical fine faces. -/
theorem actualOriginalKFlagIncidentFromIntactProduct
    (Sf:Finset F)(χ:ℝ→ℝ)(δ:ℝ)(hδ:0<δ)(ht:0<X.t)(hδt:2*δ≤1)
    (hχ:∀z,4≤z→χ z=0)
    (hIntact:(∏p∈Finset.univ\Sf,smallProfile χ (δ*X.t) (chord (X.fineGroup p)))≠0)
    (XK DK:Finset (NativeSite n))(hK:DK=actualOriginalFineBadSites X∩XK)
    (x:NativeSite n)(hx:x∈DK):
    ∃p∈Sf,x∈actualOriginalFineFaceIncident X p:=
  actualOriginalKFlagIncidentSelected X Sf χ δ hδ ht hδt hχ
    (fun p hp=>(Finset.prod_ne_zero_iff.mp hIntact) p
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hp⟩)) XK DK hK x hx

variable {M:ℕ+}(N:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
abbrev ActualFlagSeed:=actualChosenSeeds Sf Sn Bad
variable (sites:ActualFlagSeed Sf Sn Bad→Finset (NativeSite M.val))(r:ℝ)
abbrev ActualFlagSeedOwner:=originalFullSeedComponent851 sites r

/-- Actual required B owner family, with empty family iff the selected
typed seed roster is empty. -/
def actualRequiredBOwnerBank:Finset (ActualFlagSeedOwner Sf Sn Bad sites r):=by
  classical
  exact Finset.univ.image (originalFullSeedOwner851 sites r)

/-- Recorded physical flags on one B owner, only from actual output
flag typed seed occurrences; fine/noise seeds contribute none. -/
def actualBSeedFlagRecord (owner:ActualFlagSeedOwner Sf Sn Bad sites r):
    Finset (NativeSite M.val):=
  (nativeOwnerSeeds sites r owner).biUnion (fun s=>match s.1 with
    | .inr (.inr x)=>{x}
    | _=>∅)

def actualBFullHalo (owner:ActualFlagSeedOwner Sf Sn Bad sites r):
    Finset (NativeSite M.val):=
  (nativeOwnerSeeds sites r owner).biUnion (originalFullSeedHalo851 sites r)

/-- Literal B decorated output geometry retains its complete 500r
owner halo, adding it before component graph/overlap. -/
def actualBDecorate (N M : ℕ+) (Sf : Finset F) (Sn : Finset B) (Bad : Finset (NativeSite M.val)) (sites : ActualFlagSeed Sf Sn Bad → Finset (NativeSite M.val)) (r : ℝ) (owner : ActualFlagSeedOwner Sf Sn Bad sites r)
    (D:ActualOutputDecoratedRead N M):ActualOutputDecoratedRead N M:=
  {D with output:=D.output∪actualBFullHalo Sf Sn Bad sites r owner}

/-- Exact original B support is the entire halo, not a larger union.
The literal support-table radius proof supplies both inclusions below
(all numerical and negative/test dependencies strictly inside 500r).
Without these inclusions, adding an arbitrary extra read could change
the actual graph partition; the flag proof alone does not certify it. -/
theorem actualBDecorate_exactSupport
    (owner:ActualFlagSeedOwner Sf Sn Bad sites r)(D:ActualOutputDecoratedRead N M)
    (hFine:(decoratedSupport N D.fine).image (compoundNativeParent N M L cutN)
      ⊆actualBFullHalo Sf Sn Bad sites r owner)
    (hOut:D.output⊆actualBFullHalo Sf Sn Bad sites r owner):
    projectedDecoratedSupport N M L cutN (actualBDecorate N M Sf Sn Bad sites r owner D)
      =actualBFullHalo Sf Sn Bad sites r owner:=by
  ext x
  simp only [projectedDecoratedSupport,actualBDecorate,Finset.mem_union]
  constructor
  · rintro (h|h|h)
    · exact hFine h
    · exact hOut h
    · exact h
  · exact fun h=>Or.inr (Or.inr h)

theorem actualBSeedFlagRecord_member
    (owner:ActualFlagSeedOwner Sf Sn Bad sites r)(x:NativeSite M.val)
    (hx:x∈actualBSeedFlagRecord Sf Sn Bad sites r owner):
    ∃s:ActualFlagSeed Sf Sn Bad,
      s∈nativeOwnerSeeds sites r owner ∧ s.1=.inr (.inr x):=by
  classical
  obtain ⟨s,hs,hx⟩:=Finset.mem_biUnion.mp hx
  refine ⟨s,hs,?_⟩
  cases he:s.1 with
  | inl f=>simp [he] at hx
  | inr k=>
    cases k with
    | inl b=>simp [he] at hx
    | inr y=>have hy:x=y:=by simpa [he] using hx
             simpa [he,hy]

theorem actualBSeedFlagRecord_Bad
    (owner:ActualFlagSeedOwner Sf Sn Bad sites r)(x:NativeSite M.val)
    (hx:x∈actualBSeedFlagRecord Sf Sn Bad sites r owner):x∈Bad:=by
  obtain ⟨s,hs,he⟩:=actualBSeedFlagRecord_member Sf Sn Bad sites r owner x hx
  have hm:=s.2
  rw [he] at hm
  simpa [actualChosenSeeds] using hm

theorem actualBSeedFlagRecord_halo (hr:0≤r)
    (hFlag:∀s:ActualFlagSeed Sf Sn Bad,∀x:NativeSite M.val,s.1=.inr (.inr x)→sites s={x})
    (owner:ActualFlagSeedOwner Sf Sn Bad sites r)(x:NativeSite M.val)
    (hx:x∈actualBSeedFlagRecord Sf Sn Bad sites r owner):
    x∈actualBFullHalo Sf Sn Bad sites r owner:=by
  classical
  obtain ⟨s,hs,he⟩:=actualBSeedFlagRecord_member Sf Sn Bad sites r owner x hx
  apply Finset.mem_biUnion.mpr
  refine ⟨s,hs,?_⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,x,by simp [hFlag s x he],by simpa using mul_nonneg (by norm_num : (0:ℝ)≤500) hr⟩

/-- Every actual output flag has its own literal seed occurrence and
its unique true B owner in the mandatory owner bank. -/
theorem actualBSeedFlagRecord_required (x:NativeSite M.val)(hx:x∈Bad):
    ∃ owner∈actualRequiredBOwnerBank Sf Sn Bad sites r,
      x∈actualBSeedFlagRecord Sf Sn Bad sites r owner:=by
  classical
  let s:ActualFlagSeed Sf Sn Bad:=⟨.inr (.inr x),by simp [actualChosenSeeds,hx]⟩
  let owner:=originalFullSeedOwner851 sites r s
  refine ⟨owner,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨s,(nativeOwnerMembership sites r owner s).mpr rfl,?_⟩
  simp [s]

section PhysicalFlags
variable {KLabel Optional : Type}[DecidableEq KLabel][DecidableEq Optional]
local instance : DecidableEq (ActualFlagSeedOwner Sf Sn Bad sites r):=Classical.decEq _

def actualBPhysicalSelection (incoming:Finset KLabel)(optional:Finset Optional):
    ActualFiniteGasSelection (Seed:=ActualFlagSeedOwner Sf Sn Bad sites r)
      (K:=KLabel) (Optional:=Optional) where
  mandatorySeed:=actualRequiredBOwnerBank Sf Sn Bad sites r
  incomingK:=incoming
  optional:=optional

variable (incoming:Finset KLabel)(optional:Finset Optional)
abbrev ActualBPhysicalKey:=ActualSelectedGasKey (actualBPhysicalSelection Sf Sn Bad sites r incoming optional)

/-- Literal complete projected graph inserts the entire actual B halo
on each required owner, leaving all actual K/optional read records
unchanged. -/
def actualBPhysicalDecoratedRead (N M : ℕ+) (Sf : Finset F) (Sn : Finset B) (Bad : Finset (NativeSite M.val)) (sites : ActualFlagSeed Sf Sn Bad → Finset (NativeSite M.val)) (r : ℝ) (incoming : Finset KLabel) (optional : Finset Optional)
    (D : ActualBPhysicalKey Sf Sn Bad sites r incoming optional → ActualOutputDecoratedRead N M)
    (i:ActualBPhysicalKey Sf Sn Bad sites r incoming optional):ActualOutputDecoratedRead N M:=
  match i.1 with
  | .inl owner=>actualBDecorate N M Sf Sn Bad sites r owner (D i)
  | .inr _=>D i

/-- All hRecorded/hRequired obligations in finite graph flag equality
are discharged by the literal actual owner bank and complete B halo,
not arbitrary selected support coverage. Site map is actual chosen
seed projection (flag x -> {x}, definitional in both first/ordinary). -/
theorem actualBPhysicalFlags_exact (hr:0≤r)
    (hFlag:∀s:ActualFlagSeed Sf Sn Bad,∀x:NativeSite M.val,s.1=.inr (.inr x)→sites s={x})
    (D:ActualBPhysicalKey Sf Sn Bad sites r incoming optional→ActualOutputDecoratedRead N M)
    (A:Finset (ActualBPhysicalKey Sf Sn Bad sites r incoming optional))
    (hA:A∈actualSelectedGasComponents N M L cutN
      (actualBPhysicalSelection Sf Sn Bad sites r incoming optional)
      (actualBPhysicalDecoratedRead N M Sf Sn Bad sites r incoming optional D)):
    actualSelectedGasRecordedFlags M
      (actualBPhysicalSelection Sf Sn Bad sites r incoming optional)
      (actualBSeedFlagRecord Sf Sn Bad sites r) A=
    actualSelectedGasComponentFlags N M L cutN
      (actualBPhysicalSelection Sf Sn Bad sites r incoming optional)
      (actualBPhysicalDecoratedRead N M Sf Sn Bad sites r incoming optional D) Bad A:=by
  classical
  apply actualSelectedGasRecordedFlags_exact N M L cutN
  · intro i x hx
    cases he:i.1 with
    | inr k=>simp [actualSelectedGasRecordFlags,he] at hx
    | inl owner=>
      have hflag:x∈actualBSeedFlagRecord Sf Sn Bad sites r owner:=by
        simpa [actualSelectedGasRecordFlags,he] using hx
      refine ⟨actualBSeedFlagRecord_Bad Sf Sn Bad sites r owner x hflag,?_⟩
      apply actualProjectedOutputReadMem N M L cutN _ x
      simp only [actualBPhysicalDecoratedRead,he,actualBDecorate]
      exact Finset.mem_union_right _ (actualBSeedFlagRecord_halo Sf Sn Bad sites r hr hFlag owner x hflag)
  · intro x hx
    obtain ⟨owner,ho,hf⟩:=actualBSeedFlagRecord_required Sf Sn Bad sites r x hx
    let i:ActualBPhysicalKey Sf Sn Bad sites r incoming optional:=
      ⟨.inl owner,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨owner,ho,rfl⟩)⟩
    exact ⟨i,by simpa [actualSelectedGasRecordFlags,i] using hf⟩
  · exact hA
end PhysicalFlags

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOriginalKFlagIncidentSelected
#print axioms Step17Source.Occupied.HardTwo.actualBSeedFlagRecord_Bad
#print axioms Step17Source.Occupied.HardTwo.actualBSeedFlagRecord_halo
#print axioms Step17Source.Occupied.HardTwo.actualBSeedFlagRecord_required
