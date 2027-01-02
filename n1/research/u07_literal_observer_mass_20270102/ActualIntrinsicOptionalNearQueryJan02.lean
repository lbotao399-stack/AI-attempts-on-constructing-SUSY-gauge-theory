import ActualExplicitGaugeOwnerOptionalJan02
import ActualIntrinsicLocalPriorCompleteQueryJan02

/-! True optional current H200/H300/H304 complement queries.
These are structural negative seed membership tests. Their
complete typed query IDs and corresponding Bad(V) held-face
reads are immutable dependency metadata; they are not
additional numerical raw/Z operands, physical energy terms,
or an excuse to widen an already selected polymer X. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
variable (Xseed:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(r:ℝ)
local notation "possible"=>actualCorrectedPossibleSeedSitesJan02 Xseed L (id:Y→Y)

/-- Exact original near predicate uses an existential over
*all* anchors and *all* actual incident seed sites. This
includes both endpoints of a link and all four projected
vertices of a fine face whenever the original anchor
roster does. -/
def actualIntrinsicOptionalNearSitesJan02
    (k:OriginalShortMandatoryKind851)(anchors:Finset Y):Finset Y:=by
  classical
  exact Finset.univ.filter (fun y=>∃x∈anchors,dist x y≤k.radius*r)

def actualIntrinsicOptionalNearSeedLabelsJan02
    (k:OriginalShortMandatoryKind851)(anchors:Finset Y):Finset RawSeed:=
  actualCReverseSeedLabels Xseed L (id:Y→Y) (actualIntrinsicOptionalNearSitesJan02 (M:=M) r k anchors)

theorem actualIntrinsicOptionalNearSeedMemJan02
    (k:OriginalShortMandatoryKind851)(anchors:Finset Y)(s:RawSeed):
    s∈actualIntrinsicOptionalNearSeedLabelsJan02 Xseed L r k anchors↔
      ∃x∈anchors,∃y∈possible s,dist x y≤k.radius*r:=by
  classical
  rw [actualIntrinsicOptionalNearSeedLabelsJan02,actualCReverseSeedLabels_mem]
  constructor
  · rintro ⟨y,hy,hq⟩
    obtain ⟨x,hx,hxy⟩:=(Finset.mem_filter.mp hq).2
    exact ⟨x,hx,y,hy,hxy⟩
  · rintro ⟨x,hx,y,hy,hxy⟩
    exact ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hxy⟩⟩

/-- Selected optional complement means every actual queried
typed seed is absent. Thus this source needs no invented
positive owner graph join for a negative near test. -/
theorem actualIntrinsicOptionalNearAllNegativeJan02
    (k:OriginalShortMandatoryKind851)(anchors:Finset Y)
    (selected:Finset RawSeed)
    (h:¬∃s∈selected,∃x∈anchors,∃y∈possible s,dist x y≤k.radius*r):
    Disjoint selected (actualIntrinsicOptionalNearSeedLabelsJan02 Xseed L r k anchors):=by
  classical
  exact Finset.disjoint_left.mpr (fun s hs hq=>h
    ⟨s,hs,(actualIntrinsicOptionalNearSeedMemJan02 Xseed L r k anchors s).mp hq⟩)

/-- Queried actual output Bad bits require their own complete
coarse physical face reads. These are emitted held dependency
metadata, not a new active fine variable or extra factor. -/
def actualIntrinsicOptionalNearBadHeldJan02
    (k:OriginalShortMandatoryKind851)(anchors:Finset Y):Finset (Link M.val):=
  (actualIntrinsicOptionalNearSitesJan02 (M:=M) r k anchors).biUnion
    (fun y=>actualOldIncomingFlagCompleteReads432 (fromNativeSite y))

section Physical
variable {Seed:Type}[Fintype Seed]
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
local notation "Pr"=>ActualOldOwnerProfileKey432 F B N.val
local notation "H"=>ActualFirstSignedChannel432
variable (OG:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=InputRow F B)(H:=H)(Fr:=Link N.val)(De:=Link N.val)
  (Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr))

/-- The actual raw energy occurrence and original selected
mean row use their distinct literal signed physical anchor
functions, each with its original H200 mandatory radius. -/
def actualIntrinsicRawShortNearSitesJan02(p:H×RawRow F B C K):Finset Y:=
  actualIntrinsicOptionalNearSitesJan02 (M:=M) r .residualAction
    {rawAnchor (OG.fine p.1) (OG.noise p.1) (OG.coarse p.1) (OG.compl p.1) p.2}
def actualIntrinsicMeanShortNearSitesJan02(p:H×InputRow F B):Finset Y:=
  actualIntrinsicOptionalNearSitesJan02 (M:=M) r .affineRow
    {physicalAffineAnchor (OG.fine p.1) (OG.noise p.1) p.2}

/-- Only the original local paired det label has this
mandatory complement. Its true endpoint anchors are the
original physical paired window anchors. -/
def actualIntrinsicDetNearSitesJan02(p:ExplicitDetLabel N):Finset Y:=
  match p with
  | .localPair e=>actualIntrinsicOptionalNearSitesJan02 (M:=M) r .pairedWindowLog
      (actualOldDetPhysicalAnchors432 (m:=M.val) L e)
  | _=>∅

def actualIntrinsicHaarNearSitesJan02(e:Link N.val):Finset Y:=
  actualIntrinsicOptionalNearSitesJan02 (M:=M) r .regularHaarRatio
    (actualOldDetPhysicalAnchors432 (m:=M.val) L e)

/-- The actual default profile kind chooses original H300
(fine/noise/coverage) or H304 (broad displacement).
Suppressed/empty-anchors are not made into eligible tickets.
Their original coverage/active test remains a separate
source dependency. The numerical default itself is not
integrated here. -/
def actualIntrinsicDefaultNearSitesJan02(p:Pr):Finset Y:=
  actualIntrinsicOptionalNearSitesJan02 (M:=M) r (actualOldOwnerProfileKind432 p) (OG.anchorsPr p)

end Physical
end
end Step17Source.Occupied.Marked
