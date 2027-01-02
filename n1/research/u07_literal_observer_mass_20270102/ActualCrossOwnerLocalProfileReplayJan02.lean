import ActualCrossPrimaryOwnerFactorJan02
import ActualOldOwnerProfileFactors432

/-! Original mandatory owner profile roster, local instead of global
anchor equality. For two actual component owners the same near
potential physical anchor must have the same suppression/eligibility
bit. Outside coverage and active masks are unrestricted. Source-only
until actual master coimport/replay. -/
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


theorem actualCrossOwnerLocalQueryRosterJan02 {P:Type*}[Fintype P]
    (kind kind':P→OriginalShortMandatoryKind851)(anchors anchors':P→Finset Y)
    (hkind:kind=kind')
    (hanc:∀p x,(∃ y∈siteUnion G o,dist x y≤(kind p).radius*G.r)→
      (x∈anchors p↔x∈anchors' p)):
    originalFullMandatoryQueries851 G.sites G.r kind anchors o=
      originalFullMandatoryQueries851 G'.sites G'.r kind' anchors' o':=by
  classical
  subst kind'
  ext p
  rw [originalFullMandatoryQueryMem851,originalFullMandatoryQueryMem851]
  constructor
  · rintro ⟨s,hs,x,hx,y,hy,hd⟩
    have hmem:y∈siteUnion G o:=⟨s,hs,hy⟩
    obtain ⟨s',hs',hy'⟩:=(hsites ▸ hmem: y∈siteUnion G' o')
    exact ⟨s',hs',x,(hanc p x ⟨y,hmem,hd⟩).mp hx,y,hy',hr ▸ hd⟩
  · rintro ⟨s',hs',x,hx,y,hy',hd⟩
    have hmem:y∈siteUnion G o:=hsites.symm ▸ (show y∈siteUnion G' o' from ⟨s',hs',hy'⟩)
    obtain ⟨s,hs,hy⟩:=hmem
    exact ⟨s,hs,x,(hanc p x ⟨y,hmem,hr.symm ▸ hd⟩).mpr hx,y,hy,hr.symm ▸ hd⟩

local notation "EA" G=>energyAnchor G.fine G.noise G.coarse G.compl G.affine
local notation "ER" G o=>ownerRows (nativeFullH200Mask G.sites G.r o) (EA G)
local notation "DR" G o=>originalFullMandatoryQueries851 G.sites G.r (fun _=>.pairedWindowLog) G.anchorsDe o
local notation "TR" G o=>originalFullMandatoryQueries851 G.sites G.r (fun _=>.likelihood) G.anchorsTag o
local notation "PR" G o=>originalFullMandatoryQueries851 G.sites G.r G.kindPr G.anchorsPr o
local notation "FR" G o=>originalFullFrozenFor851 G.sites G.r G.frozen G.fsite o
variable (z:ι→ℝ)(z':ι'→ℝ)(β:ℂ)

/-- Same actual physical signed owner product. This statement
has no equality of the dependent global live-energy subtype
nor a globally selected component enumeration. Every premise
is a local actual original physical row/value/registry read.
The ambient physical energy anchor equality is deterministic
stage geometry; only its owned rows have numerical premises. -/
theorem actualCrossPrimaryOwnerFactorLocalProfileReplayJan02
    (hEA:EA G=EA G')(hweights:G.w=G'.w)
    (hDA:G.anchorsDe=G'.anchorsDe)(hTA:G.anchorsTag=G'.anchorsTag)
    (hPR:PR G o=PR G' o')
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
  have hpR:PR G o=PR G' o':=hPR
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

namespace XuGap
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualChosenSeedSector851 ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
  NativeSchwartz
noncomputable section
variable {F B C K:Type}[DecidableEq F][DecidableEq B]
variable {n m:ℕ}[NeZero n][NeZero m]
variable (X X':Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
variable (L:ℕ)(covered covered':Site n→Bool)(active active':Link n→Bool)

/-- Before physical suppression, register every actual potential
anchor. The negative coverage and inactive-coordinate queries
must be compared on this carrier, not merely on the postmask
nonempty anchor sets of the two selected completions. -/
def actualOldOwnerPotentialProfileAnchorsJan02:
    ActualOldOwnerProfileKey432 F B n→Finset (NativeSite m)
  | .inl p=>physicalFineIncident X L p
  | .inr (.inl b)=>physicalNoiseIncident X b
  | .inr (.inr (.inl x))=>{nativeCenteredParent L x}
  | .inr (.inr (.inr (.inl e)))=>actualOldDetPhysicalAnchors432 L e
  | .inr (.inr (.inr (.inr e)))=>actualOldDetPhysicalAnchors432 L e

theorem actualOldOwnerProfileLocalAnchorReplayJan02
    (p:ActualOldOwnerProfileKey432 F B n)(y:NativeSite m)
    (hf:∀f,physicalFineIncident X L f=physicalFineIncident X' L f)
    (hb:∀b,physicalNoiseIncident X b=physicalNoiseIncident X' b)
    (hc:∀x,y=nativeCenteredParent L x→covered x=covered' x)
    (ha:∀e,y∈actualOldDetPhysicalAnchors432 L e→active e=active' e):
    y∈actualOldOwnerProfileAnchors432 X L covered active p↔
      y∈actualOldOwnerProfileAnchors432 X' L covered' active' p:=by
  classical
  rcases p with f|b|x|e|e
  · simp [actualOldOwnerProfileAnchors432,hf]
  · simp [actualOldOwnerProfileAnchors432,hb]
  · by_cases h:y=nativeCenteredParent L x
    · simp [actualOldOwnerProfileAnchors432,hc x h]
    · cases h1:covered x <;> cases h2:covered' x <;>
        simp [actualOldOwnerProfileAnchors432,h,h1,h2]
  · by_cases h:y∈actualOldDetPhysicalAnchors432 L e
    · simp [actualOldOwnerProfileAnchors432,ha e h]
    · cases h1:active e <;> cases h2:active' e <;>
        simp [actualOldOwnerProfileAnchors432,h,h1,h2]
  · by_cases h:y∈actualOldDetPhysicalAnchors432 L e
    · simp [actualOldOwnerProfileAnchors432,ha e h]
    · cases h1:active e <;> cases h2:active' e <;>
        simp [actualOldOwnerProfileAnchors432,h,h1,h2]

/-- Direct five-case original value replay. Each condition refers
only to the one selected physical label and its actual chart
argument. No aggregate owner value equality is assumed. -/
theorem actualOldOwnerProfileLocalValueReplayJan02
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
    (Sf Sf':Finset F)(Sn Sn':Finset B)(bad bad':Site n→Bool)
    (rlink rlink':Link n→ℝ)
    (p:ActualOldOwnerProfileKey432 F B n)
    (ht:X.t=X'.t)
    (hF:∀f,p=.inl f→((f∈Sf↔f∈Sf')∧chord (X.fineGroup f)=chord (X'.fineGroup f)))
    (hB:∀b,p=.inr (.inl b)→((b∈Sn↔b∈Sn')∧chord (X.noiseGroup b)=chord (X'.noiseGroup b)))
    (hC:∀x,p=.inr (.inr (.inl x))→covered x=covered' x ∧ bad x=bad' x)
    (hA:∀e,p=.inr (.inr (.inr (.inl e)))∨p=.inr (.inr (.inr (.inr e)))→
      active e=active' e∧(active e=true→rlink e=rlink' e)):
    actualOldOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink p=
      actualOldOwnerProfileValue432 X' χ rho δ W cchart Sf' Sn' covered' bad' active' rlink' p:=by
  classical
  rcases p with f|b|x|e|e
  · obtain ⟨hm,hv⟩:=hF f rfl
    by_cases h:f∈Sf
    · simp [actualOldOwnerProfileValue432,h,hm.mp h,ht,hv]
    · have h':f∉Sf':=fun q=>h (hm.mpr q)
      simp [actualOldOwnerProfileValue432,h,h',ht,hv]
  · obtain ⟨hm,hv⟩:=hB b rfl
    by_cases h:b∈Sn
    · simp [actualOldOwnerProfileValue432,h,hm.mp h,ht,hv]
    · have h':b∉Sn':=fun q=>h (hm.mpr q)
      simp [actualOldOwnerProfileValue432,h,h',ht,hv]
  · obtain ⟨hc,hb⟩:=hC x rfl
    simp [actualOldOwnerProfileValue432,hc,hb]
  · obtain ⟨ha,hr⟩:=hA e (.inl rfl)
    cases h:active e
    · simp [actualOldOwnerProfileValue432,h,←ha]
    · simp [actualOldOwnerProfileValue432,h,←ha,ht,hr h]
  · obtain ⟨ha,hr⟩:=hA e (.inr rfl)
    cases h:active e
    · simp [actualOldOwnerProfileValue432,h,←ha]
    · simp [actualOldOwnerProfileValue432,h,←ha,hr h]
end
end XuGap
