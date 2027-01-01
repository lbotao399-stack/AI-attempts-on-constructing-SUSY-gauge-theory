import ActualOldReversePhysicalOwnerGeometryValues432
import ActualOldSignedPhysicalOrientedAnchor432

/-! Signed PULL chart all-H geometry correction. Use the literal
native Author chart→physical ORIENTED INITIAL site, not the lower
positive stored face base. Old numeric rows/Val unchanged.
potF/potB must be actual complete physical stored positive
link lists, separately decoded under the same signed channel.
Source-only. -/
namespace XuGap.ActualOldReversePhysicalOwnerGeometryValues432
open ActualGeneratedComponentIntegrated851 ActualGeneratedSeedGeometry851
 ActualGeneratedAffineMask851 ActualGeneratedAffineSource851
 ActualOwnerNativeAnchorAffineBind851 ActualSixPhysicalRows851
 ActualPhysicalRowPriceBinding851 ActualFiniteSU2OverlapU01
 NativeSchwartz ActualInnerUnionReserve851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
variable {Seed F B C K Fr De Pr:Type}[Fintype Seed][Fintype F][Fintype B]
  [Fintype C][Fintype K][Fintype De][Fintype Pr][DecidableEq F][DecidableEq C]

def actualOldReverseSignedFineAnchor432
    (Xref:H→Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
    (cutF:Paper.Lattice N)(L:ℕ)(h:H)(p:F):NativeSite M.val:=
  actualOldSignedFineAnchor432 L cutF h ((Xref h).fx p)

def actualOldReverseSignedNoiseAnchor432
    (Xref:H→Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
    (cutC:Paper.Lattice M)(h:H)(p:B):NativeSite M.val:=
  actualOldSignedCoarseAnchor432 cutC h ((Xref h).bond p).1

def actualOldReverseSignedCoarseAnchor432
    (Xref:H→Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
    (cutC:Paper.Lattice M)(h:H)(p:C):NativeSite M.val:=
  actualOldSignedCoarseAnchor432 cutC h ((Xref h).cx p)

/-- Actual complete chart positive stored-key query list transported
under the SAME signed channel. Negative image uses original native
predecessor decoder, not just oriented image site. Keep the original
chart list separately as numbered read provenance. -/
def actualOldReverseSignedPhysicalPotential432
    (cutF:Paper.Lattice N)(h:H)(P:Finset (Link N.val)):Finset (Link N.val):=
  P.image (actualOldOrdinarySignedNativeStored432 cutF h)

theorem actualOldReverseSignedPhysicalPotentialMem432
    (cutF:Paper.Lattice N)(h:H)(P:Finset (Link N.val))(e:Link N.val):
    e∈actualOldReverseSignedPhysicalPotential432 cutF h P↔
      ∃p∈P,actualOldOrdinarySignedNativeStored432 cutF h p=e:=by
  classical
  exact Finset.mem_image

/-- The transformed possible-link lists are PHYSICAL stored
positive keys, including actual inverse-predecessor reads.
The original oriented chart row numeric labels stay fixed. -/
def actualOldReverseSignedChartOwnerGeometry432
    (Xref:H→Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(L:ℕ)(tree:Link N.val→Bool)
    (potF:H→F→Finset (Link N.val))(potB:H→B→Finset (Link N.val))
    (complChart:H→K→Site M.val)(w:H→ℝ)
    (frozen:Finset Fr)(fsite:Fr→NativeSite M.val)
    (anchorsDe:De→Finset (NativeSite M.val))
    (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
    (anchorsPr:Pr→Finset (NativeSite M.val))(kindPr:Pr→OriginalShortMandatoryKind851):
    ActualOwnerGeometry (Y:=NativeSite M.val)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
      (A:=InputRow F B)(H:=H)(Fr:=Fr)(De:=De)(Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr):=
  let fine:=actualOldReverseSignedFineAnchor432 Xref cutF L
  let noise:=actualOldReverseSignedNoiseAnchor432 Xref cutC
  {sites:=sites,r:=r,fine:=fine,noise:=noise,
    coarse:=actualOldReverseSignedCoarseAnchor432 Xref cutC,
    compl:=fun h p=>actualOldSignedCoarseAnchor432 cutC h (complChart h p),
    affine:=fun h=>physicalAffineAnchor (fine h) (noise h),
    w:=w,selected:=fun h=>physicalAffineSelected
      (actualGeneratedSelectedRow sites L r tree (potF h))
      (actualGeneratedSelectedRow sites L r tree (potB h)),
    frozen:=frozen,fsite:=fsite,anchorsDe:=anchorsDe,anchorsTag:=anchorsTag,
    anchorsPr:=anchorsPr,kindPr:=kindPr}

/-- hNoInner applies to the genuine oriented physical anchor,
not to the chart numeric site or lower sorted face base. -/
theorem actualOldReverseSignedChartNoInner432
    (Xref:H→Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (sites:Seed→Finset (NativeSite M.val))(r cap:ℝ)(L:ℕ)(hb:2*r≤10*r-cap)
    (tree:Link N.val→Bool)(potF:H→F→Finset (Link N.val))(potB:H→B→Finset (Link N.val))
    (complChart:H→K→Site M.val)(w:H→ℝ)
    (frozen:Finset Fr)(fsite:Fr→NativeSite M.val)
    (anchorsDe:De→Finset (NativeSite M.val))
    (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
    (anchorsPr:Pr→Finset (NativeSite M.val))(kindPr:Pr→OriginalShortMandatoryKind851)
    (hF:∀ h p e,e∈potF h p→dist (actualOldReverseSignedFineAnchor432 Xref cutF L h p)
      (nativeCenteredParent (m:=M.val) L e.1)≤cap)
    (hB:∀ h p e,e∈potB h p→dist (actualOldReverseSignedNoiseAnchor432 Xref cutC h p)
      (nativeCenteredParent (m:=M.val) L e.1)≤cap):
    let G:=actualOldReverseSignedChartOwnerGeometry432 Xref cutF cutC sites r L tree potF potB
      complChart w frozen fsite anchorsDe anchorsTag anchorsPr kindPr
    ∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false:=by
  intro G owner h p hInner
  exact actualGeneratedPhysicalNoInner sites L r cap hb tree
    (actualOldReverseSignedFineAnchor432 Xref cutF L) (actualOldReverseSignedNoiseAnchor432 Xref cutC)
    potF potB hF hB owner h p hInner
end
end XuGap.ActualOldReversePhysicalOwnerGeometryValues432
