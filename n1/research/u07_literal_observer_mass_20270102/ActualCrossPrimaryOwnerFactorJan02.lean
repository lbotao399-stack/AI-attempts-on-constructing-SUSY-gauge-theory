import ActualOldReverseLocalOwnerScalarWeight432
import OriginalActualGeneratedMandatorySplit851

/-! Actual mandatory scalar owner replay across DIFFERENT selected
primary seed types and Used coordinate sets. Strip the dependent
live-energy subtype only via the original actualGeneratedMandatoryProduct:
inactive affine/mean factors are unit algebraically, not added
physical labels, graph incidences or numerical reads. Owner masks,
other rosters and raw/frozen geometry are actual local physical sets.
Source candidate. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 NativeSchwartz
open ActualSelectedEnergyRoster851 ActualSeedOwnerCardinality851
open ActualInnerUnionReserve851 ActualGeneratedMandatorySplit851
open ActualEnergyOccurrence851 ActualSixPhysicalRows851
open ActualOwnerEnergyExponential851
open scoped BigOperators
noncomputable section
variable {Y Seed Seed' F B C K A H Fr De Tag Pr ι ι':Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype Seed']
 [Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H]
 [Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype ι][DecidableEq ι][Fintype ι'][DecidableEq ι']
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (G':ActualOwnerGeometry (Y:=Y)(Seed:=Seed')(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V':ActualOwnerValues (Z:=ι'→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (o:originalFullSeedComponent851 G.sites G.r)
variable (o':originalFullSeedComponent851 G'.sites G'.r)
local notation "siteUnion" G o=>{y:Y|∃s,originalFullSeedOwner851 G.sites G.r s=o∧y∈G.sites s}
variable (hsites:siteUnion G o=siteUnion G' o')
variable (hr:G.r=G'.r)

/-- Exact common radius query of any fixed physical mandatory
label, including negative answers. The actual owner union
of all seed endpoints is the physical intrinsic source. -/
theorem actualCrossOwnerQueryRosterJan02 {P:Type*}[Fintype P]
    (kind kind':P→OriginalShortMandatoryKind851)(anchors anchors':P→Finset Y)
    (hkind:kind=kind')(hanc:anchors=anchors'):
    originalFullMandatoryQueries851 G.sites G.r kind anchors o=
      originalFullMandatoryQueries851 G'.sites G'.r kind' anchors' o':=by
  classical
  subst kind'
  subst anchors'
  ext p
  rw [originalFullMandatoryQueryMem851,originalFullMandatoryQueryMem851]
  constructor
  · rintro ⟨s,hs,x,hx,y,hy,hd⟩
    have hmem:y∈siteUnion G' o':=hsites ▸ (show y∈siteUnion G o from ⟨s,hs,hy⟩)
    obtain ⟨s',hs',hy'⟩:=hmem
    exact ⟨s',hs',x,hx,y,hy',hr ▸ hd⟩
  · rintro ⟨s',hs',x,hx,y,hy',hd⟩
    have hmem:y∈siteUnion G o:=hsites.symm ▸ (show y∈siteUnion G' o' from ⟨s',hs',hy'⟩)
    obtain ⟨s,hs,hy⟩:=hmem
    exact ⟨s,hs,x,hx,y,hy,hr.symm ▸ hd⟩

theorem actualCrossOwnerH200MaskJan02:
    nativeFullH200Mask G.sites G.r o=nativeFullH200Mask G'.sites G'.r o':=by
  classical
  funext x
  unfold nativeFullH200Mask ownerH200
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨s,hs,y,hy,h⟩
    have hmem:y∈siteUnion G' o':=hsites ▸ (show y∈siteUnion G o from ⟨s,hs,hy⟩)
    obtain ⟨s',hs',hy'⟩:=hmem
    exact ⟨s',hs',y,hy',hr ▸ h⟩
  · rintro ⟨s',hs',y,hy',h⟩
    have hmem:y∈siteUnion G o:=hsites.symm ▸ (show y∈siteUnion G' o' from ⟨s',hs',hy'⟩)
    obtain ⟨s,hs,hy⟩:=hmem
    exact ⟨s,hs,y,hy,hr.symm ▸ h⟩

local notation "EA" G=>energyAnchor G.fine G.noise G.coarse G.compl G.affine
local notation "ER" G o=>ownerRows (nativeFullH200Mask G.sites G.r o) (EA G)
local notation "DR" G o=>originalFullMandatoryQueries851 G.sites G.r (fun _=>.pairedWindowLog) G.anchorsDe o
local notation "TR" G o=>originalFullMandatoryQueries851 G.sites G.r (fun _=>.likelihood) G.anchorsTag o
local notation "PR" G o=>originalFullMandatoryQueries851 G.sites G.r G.kindPr G.anchorsPr o
local notation "FR" G o=>originalFullFrozenFor851 G.sites G.r G.frozen G.fsite o
/-- Frozen Haar factor membership uses the complete genuine
H500 site halo and the actual frozen bit, not local active
cardinality. Compare only frozen bits on the common halo. -/
theorem actualCrossOwnerFrozenRosterJan02
    (hsite:G.fsite=G'.fsite)
    (hfrozen:∀l:Fr,(∃y∈siteUnion G o,dist (G.fsite l) y≤500*G.r)→
      (l∈G.frozen↔l∈G'.frozen)):
    FR G o=FR G' o':=by
  classical
  ext l
  have ha:(∃s,originalFullSeedOwner851 G.sites G.r s=o∧
      G.fsite l∈originalFullSeedHalo851 G.sites G.r s)↔
      ∃y∈siteUnion G o,dist (G.fsite l) y≤500*G.r:=by
    simp only [originalFullSeedHalo851,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨s,hs,y,hy,hd⟩
      exact ⟨y,⟨s,hs,hy⟩,hd⟩
    · rintro ⟨y,⟨s,hs,hy⟩,hd⟩
      exact ⟨s,hs,y,hy,hd⟩
  have hb:(∃s,originalFullSeedOwner851 G'.sites G'.r s=o'∧
      G'.fsite l∈originalFullSeedHalo851 G'.sites G'.r s)↔
      ∃y∈siteUnion G o,dist (G.fsite l) y≤500*G.r:=by
    rw [hsite,hr,hsites]
    simp only [originalFullSeedHalo851,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨s,hs,y,hy,hd⟩
      exact ⟨y,⟨s,hs,hy⟩,hd⟩
    · rintro ⟨y,⟨s,hs,hy⟩,hd⟩
      exact ⟨s,hs,y,hy,hd⟩
  simp only [originalFullFrozenFor851,Finset.mem_filter,ha,hb]
  constructor
  · rintro ⟨hl,hq⟩
    exact ⟨(hfrozen l hq).mp hl,hq⟩
  · rintro ⟨hl,hq⟩
    exact ⟨(hfrozen l hq).mpr hl,hq⟩

variable (z:ι→ℝ)(z':ι'→ℝ)(β:ℂ)

/-- Same actual physical signed owner product. This statement
has no equality of the dependent global live-energy subtype
nor a globally selected component enumeration. Every premise
is a local actual original physical row/value/registry read.
The ambient physical energy anchor equality is deterministic
stage geometry; only its owned rows have numerical premises. -/
theorem actualCrossPrimaryOwnerFactorReplayJan02
    (hEA:EA G=EA G')(hweights:G.w=G'.w)
    (hDA:G.anchorsDe=G'.anchorsDe)(hTA:G.anchorsTag=G'.anchorsTag)
    (hPA:G.anchorsPr=G'.anchorsPr)(hPK:G.kindPr=G'.kindPr)
    (hFR:FR G o=FR G' o')
    (hraw:∀l∈ER G o,∀p,l.2=.inl p→rawValue (V.rows z l.1) p=rawValue (V'.rows z' l.1) p)
    (hsel:∀l∈ER G o,∀a,l.2=.inr (.inl a)∨l.2=.inr (.inr a)→G.selected l.1 a=G'.selected l.1 a)
    (hcur:∀l∈ER G o,∀a,l.2=.inr (.inl a)→G.selected l.1 a=true→V.cur z l.1 a=V'.cur z' l.1 a)
    (hmean:∀l∈ER G o,∀a,l.2=.inr (.inr a)→G.selected l.1 a=true→V.mean z l.1 a=V'.mean z' l.1 a)
    (hdet:∀d∈DR G o,V.detLog z d=V'.detLog z' d)
    (htag:∀t∈TR G o,V.likelihood z t=V'.likelihood z' t)
    (hprof:∀p∈PR G o,V.profile z p=V'.profile z' p)
    (hsg:V.sg z=V'.sg z'):
    actualOldReverseSelectedOwnerFactor432 G V β o z=
      actualOldReverseSelectedOwnerFactor432 G' V' β o' z':=by
  classical
  unfold actualOldReverseSelectedOwnerFactor432 actualMandatoryValue
  rw [actualGeneratedMandatoryProduct,actualGeneratedMandatoryProduct]
  have heR:ER G o=ER G' o':=by rw [actualCrossOwnerH200MaskJan02 G G' o o' hsites hr,hEA]
  have hdR:DR G o=DR G' o':=actualCrossOwnerQueryRosterJan02 G G' o o' hsites hr _ _ _ _ rfl hDA
  have htR:TR G o=TR G' o':=actualCrossOwnerQueryRosterJan02 G G' o o' hsites hr _ _ _ _ rfl hTA
  have hpR:PR G o=PR G' o':=actualCrossOwnerQueryRosterJan02 G G' o o' hsites hr _ _ _ _ hPK hPA
  rw [←heR,←hdR,←htR,←hpR,←hFR]
  have he:∀l∈ER G o,energyValue (V.rows z) G.w G.selected (V.cur z) (V.mean z) l=
      energyValue (V'.rows z') G'.w G'.selected (V'.cur z') (V'.mean z') l:=by
    intro l hl
    rcases h:l.2 with p|a|a
    · simp only [energyValue,h,hweights,hraw l hl p h]
    · simp only [energyValue,h]
      rw [←hsel l hl a (Or.inl h)]
      split
      next hs=>rw [hcur l hl a h hs]
      next _=>rfl
    · simp only [energyValue,h]
      rw [←hsel l hl a (Or.inr h)]
      split
      next hs=>rw [hmean l hl a h hs]
      next _=>rfl
  congr 1
  · congr 1
    · exact Finset.prod_congr rfl (fun l hl=>by rw [he l hl])
    · congr 1
      · exact Finset.prod_congr rfl (fun d hd=>by rw [hdet d hd])
      · congr 1
        · exact Finset.prod_congr rfl (fun t ht=>by rw [htag t ht])
        · exact Finset.prod_congr rfl hprof
  · simp only [actualFrozenValue,hsg]

end
end XuGap.ActualGeneratedComponentIntegrated851
