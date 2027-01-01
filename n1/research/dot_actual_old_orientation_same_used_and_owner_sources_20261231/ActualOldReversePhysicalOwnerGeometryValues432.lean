import ActualOldReverseLikelihoodOwnerRoster432
import OriginalActualGeneratedComponentIntegrated851
import OriginalActualGeneratedAffineSource851

/-! Literal reverse physical current owner geometry and values.
Geometry from the fixed actual old row bank and genuine possible-
link selectors, values from the actual moving selected numerical
chart: six physical rows, same affine current/mean with sqrt(w),
actual H1 likelihood at held tags and ORIGINAL raw source U(z).
No forward normalized density, separate physical likelihood
callback or arbitrary selected mask. The actual fixed row shape
and numerical/branch source receipt remain explicit. Source-only. -/
namespace XuGap.ActualOldReversePhysicalOwnerGeometryValues432
open ActualGeneratedComponentIntegrated851 ActualGeneratedSeedGeometry851
  ActualGeneratedAffineMask851 ActualGeneratedAffineSource851
  ActualOwnerNativeAnchorAffineBind851 ActualSixPhysicalRows851
  ActualPhysicalRowPriceBinding851 ActualFiniteSU2OverlapU01
  NativeSchwartz ActualInnerUnionReserve851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed F B C K H Fr De Pr:Type}[Fintype Seed][Fintype F][Fintype B]
  [Fintype C][Fintype K][Fintype H][Fintype De][Fintype Pr][DecidableEq F][DecidableEq C]
variable {Z S:Type*}{TagA TagB Box:Type*}[Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box]

def actualOldReversePhysicalOwnerGeometry432
    (Xref:H→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(L:ℕ)(tree:Link n→Bool)
    (potF:H→F→Finset (Link n))(potB:H→B→Finset (Link n))
    (compl:H→K→NativeSite m)(w:H→ℝ)
    (frozen:Finset Fr)(fsite:Fr→NativeSite m)
    (anchorsDe:De→Finset (NativeSite m))
    (anchorsTag:ActualOldReverseLikelihoodKey432 m→Finset (NativeSite m))
    (anchorsPr:Pr→Finset (NativeSite m))(kindPr:Pr→OriginalShortMandatoryKind851):
    ActualOwnerGeometry (Y:=NativeSite m)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
      (A:=InputRow F B)(H:=H)(Fr:=Fr)(De:=De)(Tag:=ActualOldReverseLikelihoodKey432 m)(Pr:=Pr):=
  let fine:=fun h p=>nativeCenteredParent (m:=m) L ((Xref h).fx p)
  let noise:=fun h q=>toNativeSite ((Xref h).bond q).1
  {sites:=sites,r:=r,fine:=fine,noise:=noise,
    coarse:=fun h q=>toNativeSite ((Xref h).cx q),compl:=compl,
    affine:=fun h=>physicalAffineAnchor (fine h) (noise h),
    w:=w,selected:=fun h=>physicalAffineSelected
      (actualGeneratedSelectedRow sites L r tree (potF h))
      (actualGeneratedSelectedRow sites L r tree (potB h)),
    frozen:=frozen,fsite:=fsite,anchorsDe:=anchorsDe,anchorsTag:=anchorsTag,
    anchorsPr:=anchorsPr,kindPr:=kindPr}

def actualOldReversePhysicalOwnerValues432
    (X:Z→H→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (w:H→ℝ)
    (affF meanF:Z→H→F→Fin 2→Fin 3→ℝ)
    (affB meanB:Z→H→B→Fin 3→ℝ)
    (sg:Z→ℂ)(detLog:Z→De→ℂ)(profile:Z→Pr→ℂ)
    (JN:ℕ)
    (siteOK:S→Config n→Site m→Prop)(eligible:S→Config n→Site m→TagA→Prop)
    (bondOK:S→Config n→(Site m→TagA)→Link m→Prop)
    (decode:Link m→(Fin JN→Box)→TagB)
    (x:Z→S)(U:Z→Config n)(a:Site m→TagA)(b:Link m→TagB):
    ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)(A:=InputRow F B)
      (H:=H)(De:=De)(Tag:=ActualOldReverseLikelihoodKey432 m)(Pr:=Pr):=
  {rows:=fun z h=>(X z h).eval,
    cur:=fun z h=>weightedPhysicalAffine (w h) (affF z h) (affB z h),
    mean:=fun z h=>weightedPhysicalAffine (w h) (meanF z h) (meanB z h),
    sg:=sg,detLog:=detLog,profile:=profile,
    likelihood:=fun z=>actualOldReverseLikelihoodValue432 JN siteOK eligible bondOK decode (x z) (U z) a b}

/-- The physical complete possible-link list of the fixed branch
gives no inner selected row, not a scalar hNoInner entry. -/
theorem actualOldReversePhysicalOwnerNoInner432
    (Xref:H→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
    (sites:Seed→Finset (NativeSite m))(r cap:ℝ)(L:ℕ)(hb:2*r≤10*r-cap)
    (tree:Link n→Bool)(potF:H→F→Finset (Link n))(potB:H→B→Finset (Link n))
    (compl:H→K→NativeSite m)(w:H→ℝ)
    (frozen:Finset Fr)(fsite:Fr→NativeSite m)
    (anchorsDe:De→Finset (NativeSite m))
    (anchorsTag:ActualOldReverseLikelihoodKey432 m→Finset (NativeSite m))
    (anchorsPr:Pr→Finset (NativeSite m))(kindPr:Pr→OriginalShortMandatoryKind851)
    (hF:∀ h p e,e∈potF h p→
      dist (nativeCenteredParent (m:=m) L ((Xref h).fx p)) (nativeCenteredParent (m:=m) L e.1)≤cap)
    (hB:∀ h p e,e∈potB h p→
      dist (toNativeSite ((Xref h).bond p).1) (nativeCenteredParent (m:=m) L e.1)≤cap):
    let G:=actualOldReversePhysicalOwnerGeometry432 Xref sites r L tree potF potB compl w
      frozen fsite anchorsDe anchorsTag anchorsPr kindPr
    ∀owner h p,actualInnerUnionMask G.sites G.r owner (G.affine h p)=true→G.selected h p=false:=by
  intro G owner h p hInner
  exact actualGeneratedPhysicalNoInner sites L r cap hb tree
    (fun h p=>nativeCenteredParent (m:=m) L ((Xref h).fx p))
    (fun h q=>toNativeSite ((Xref h).bond q).1)
    potF potB hF hB owner h p hInner
end
end XuGap.ActualOldReversePhysicalOwnerGeometryValues432
