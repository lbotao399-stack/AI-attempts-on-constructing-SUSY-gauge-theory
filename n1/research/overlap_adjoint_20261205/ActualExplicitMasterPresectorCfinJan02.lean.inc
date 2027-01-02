-- Import ActualPresectorFiniteRealR0ProductCapJan02.
-- Insert after actualExplicitMasterLocalRatioRootProductExactJan02.
-- Genuine fixed reference finite key population bounds every
-- selected primary order, with the original rank in the same
-- pre-sector cutoff roster. The numerical caps below are
-- crude admission caps, distinct from the sharp rooted price.

theorem actualExplicitMasterGlobalOrderFixedCardLeJan02
    (hRank:∀k:Key,actualCrossPrimaryMasterKeyJan02 seedIso regionNameIso globalTicket.val k∈globalPhysicalKeyRoster)
    (hStrict:globalOrder.Pairwise (fun a b=>globalPhysicalKeyRank
      (actualCrossPrimaryMasterKeyJan02 seedIso regionNameIso globalTicket.val a)<
      globalPhysicalKeyRank (actualCrossPrimaryMasterKeyJan02 seedIso regionNameIso globalTicket.val b))):
    globalOrder.length≤globalPhysicalKeyRoster.card:=by
  classical
  let L0:=globalOrder.map (actualCrossPrimaryMasterKeyJan02 seedIso regionNameIso globalTicket.val)
  have hn:L0.Nodup:=by
    unfold L0
    change List.Pairwise (·≠·) _
    rw [List.pairwise_map]
    exact hStrict.imp (fun a b h=>by intro he;rw [he] at h;exact (lt_irrefl _ h))
  have hsub:L0.toFinset⊆globalPhysicalKeyRoster:=by
    intro k hk
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hk)
    exact hRank q
  calc
    globalOrder.length=L0.length:=by simp [L0]
    _=L0.toFinset.card:=(List.toFinset_card_of_nodup hn).symm
    _≤globalPhysicalKeyRoster.card:=Finset.card_le_card hsub

/-- Same exact original nonratio optional list in the k=0
R0 positive product, without ratio labels a second time. -/
def actualExplicitMasterCurrentR0ListJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ):List ℝ:=
  let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
  (actualOldGammaNonRatioOptional432 sites r mult Kset O C.gaugeStep.L C.cutF
    (GlobalTable p).table.decorated (actualExplicitMasterReboundComponentJan02 anchor σ ls)
    (actualExplicitGlobalMasterLocalRatioKeyJan02 σ)).toList.map
      (fun q=>if h:q∈LocalOpt anchor σ ls then
        actualExplicitMasterLocalCurrentUniformPriceJan02 anchor σ ls χHard χOut CLout dOut ⟨q,h⟩ else 0)

theorem actualExplicitMasterCurrentR0ListProdJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ):
    (actualExplicitMasterCurrentR0ListJan02 anchor σ ls).prod=
      actualExplicitMasterLocalBasePriceJan02 anchor σ ls
        (actualExplicitMasterLocalCurrentUniformPriceJan02 anchor σ ls χHard χOut CLout dOut):=by
  unfold actualExplicitMasterCurrentR0ListJan02 actualExplicitMasterLocalBasePriceJan02
  simp only [Finset.prod_map_toList]

def actualExplicitMasterRatioR0ListJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ):List ℝ:=
  (Finset.univ:Finset (actualExplicitGlobalMasterLocalRatiosJan02 σ)).toList.map
    (actualExplicitMasterLocalRatioXJan02 anchor σ ls)

theorem actualExplicitMasterRatioR0ListProdJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)(Kc:ℝ):
    ((actualExplicitMasterRatioR0ListJan02 anchor σ ls).map
      (fun x=>x*Real.exp ((2+8*Kc)*x))).prod=
      actualExplicitMasterLocalRatioRootProductJan02 anchor σ ls Kc:=by
  unfold actualExplicitMasterRatioR0ListJan02 actualExplicitMasterLocalRatioRootProductJan02
  simp only [List.map_map,Finset.prod_map_toList,Function.comp_def]

/-- Every actual selected optional/ratio price lives on
the true complete key roster, itself bounded by the same
fixed pre-sector physical cutoff cardinal. -/
theorem actualExplicitMasterOneStageR0CountsJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ):
    (actualExplicitMasterCurrentR0ListJan02 anchor σ ls).length≤globalOrder.length∧
    (actualExplicitMasterRatioR0ListJan02 anchor σ ls).length≤globalOrder.length:=by
  classical
  have hCard:Fintype.card Key=globalOrder.length:=by
    have h:globalOrder.toFinset=(Finset.univ:Finset Key):=by ext k; simp [hAll k]
    rw [←Finset.card_univ,←h,List.toFinset_card_of_nodup hOrder] 
  have hOpt:Fintype.card O≤Fintype.card Key:=
    Fintype.card_le_of_injective _ (actualOldCurrentOptionalGasKey_inj432 sites r mult Kset O)
  constructor
  · unfold actualExplicitMasterCurrentR0ListJan02
    simp only [List.length_map,Finset.length_toList]
    rw [←hCard]
    refine (Finset.card_le_card ?_).trans (by simpa only [Fintype.card_coe] using hOpt)
    unfold actualOldGammaNonRatioOptional432 actualOldGammaCurrentOptional432
    exact Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)
  · unfold actualExplicitMasterRatioR0ListJan02
    simp only [List.length_map,Finset.length_toList,Finset.card_univ]
    rw [←hCard]
    let f:(actualExplicitGlobalMasterLocalRatiosJan02 σ)→Key:=fun g=>
      actualOldCurrentOptionalGasKey432 sites r mult Kset O ⟨globalRatioKey g.val,hGlobalR g.val⟩
    exact Fintype.card_le_of_injective f (fun i j h=>Subtype.ext (globalRatioKey.injective
      (congrArg Subtype.val ((actualOldCurrentOptionalGasKey_inj432 sites r mult Kset O) h))))

/-- Literal selected score-length bound: two prior factors
per actual role (+ terminal invalid zero), the 3 fixed scalar
factors, one post factor per member key, one actual choice
factor per numbered inherited/comparison slot (+ invalid
zero), and the true degree factor. Current master has no
raw prefix. -/
theorem actualExplicitMasterR0ScoreLengthJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)(ρ:ℝ)
    (cPrior:ActualOldComponentInheritedRole432 DMn.shape SLMn.shape mult→Finset Mark→Bs→ℝ)
    (cW:ActualOldWickPrimitivePrice432 WMaster)
    (cD:ActualPostGraphKey DMn.shape→ℝ)(cSL:ActualClosedScalarKey SLMn.shape→ℝ):
    (actualExplicitMasterLocalWeightedStaticScoreCapsJan02 anchor σ ls ρ cPrior cW cD cSL).length≤
      3*globalOrder.length+2*Fintype.card (SignedSlot (Slot N.val))+6:=by
  classical
  let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
  let A:=actualExplicitMasterLocalIncomingBasisJan02 anchor σ p
  let B:=actualExplicitMasterLocalComparisonBasisJan02 anchor σ p
  have hRoles:(LocalRoles σ).length≤globalOrder.length:=
    (List.length_filterMap_le _ _).trans (List.length_filter_le _ _)
  have hPost:(globalOrder.filter (fun k=>k∈σ.members)).length≤globalOrder.length:=List.length_filter_le _ _
  have hA:A.card≤Fintype.card (SignedSlot (Slot N.val)):=Finset.card_le_univ A
  have hB:B.card≤Fintype.card (SignedSlot (Slot N.val)):=Finset.card_le_univ B
  unfold actualExplicitMasterLocalWeightedStaticScoreCapsJan02
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  have hPrior:=actualCorrectedChosenPriorStaticCapsLengthJan02
    ((LocalRoles σ).map cPrior)
    (ActualExplicitProvenanceChainFiberJan02.basisUnion
      ((actualExplicitMasterLocalFirstTraceJan02 anchor σ p).map (fun t=>t.2.2)))
    (actualExplicitMasterLocalMarkChainJan02 anchor σ p) A
    (actualExplicitMasterLocalBasisChainJan02 anchor σ p)
  simp only [List.length_map] at hPrior
  let d:=actualExplicitMasterActualLocalAssignmentJan02 anchor σ p
    (actualExplicitMasterLocalRepresentativeMemJan02 anchor σ ls)
  let key:=actualOldLaterInheritedThreeListKey432 A B
  have hW:=actualCorrectedSelectedWickStaticCapsLengthJan02
    (fun i q=>cW.wo (key i) q.1 q.2) (fun i j q=>cW.wp (key i) (key j) q) d
  have hn:(actualOldThreeListWord ([]:List (OldRawIndex N.val)) (A.sort (·≤·)) (B.sort (·≤·))).length=
      A.card+B.card:=by rw [actualOldThreeListWordLength]; simp
  change (actualCorrectedSelectedWickStaticCapsJan02 _ _ d).length≤
    (actualOldThreeListWord ([]:List (OldRawIndex N.val)) (A.sort (·≤·)) (B.sort (·≤·))).length+1 at hW
  rw [hn] at hW
  omega

/-- Same single normalized Gaussian phase cap, with the actual
colored Used subset injected into the entire physical fine
link × three-color roster. This is a finite-stage crude bound,
not a thermodynamic volume estimate or a mass-gap premise. -/
theorem actualExplicitMasterCfinPhaseCapJan02(anchor:Key)(σ:Signature)(hβ:0<β.re):
    let A:=Aσ anchor σ
    0≤(‖β‖/β.re)^((Fintype.card A.used:ℝ)/2)∧
    (‖β‖/β.re)^((Fintype.card A.used:ℝ)/2)≤
      (max 1 (‖β‖/β.re))^((Fintype.card (Link N.val×Fin 3):ℝ)/2):=by
  intro A
  have hd:Fintype.card A.used≤Fintype.card (Link N.val×Fin 3):=
    Fintype.card_le_of_injective (fun i:A.used=>A.w.loc i.val)
      (fun i j hij=>Subtype.ext (A.w.loc.injective hij))
  refine ⟨Real.rpow_nonneg (div_nonneg (norm_nonneg _) hβ.le) _,?_⟩
  calc
    _≤(max 1 (‖β‖/β.re))^((Fintype.card A.used:ℝ)/2):=
      Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hβ.le) (le_max_right _ _) (by positivity)
    _≤_:=Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by norm_num))

/-- Actual canonical real R0: one explicit crude uniform
finite-stage bound, with exponents fixed by the ORIGINAL
pre-sector cutoff roster, physical signed slot cardinal
and actual physical colored link cardinal. It does not
replace the positive all-role rooted estimate. -/
def actualExplicitMasterPresectorCfinJan02(Vcap Scap Xcap Kc:ℝ):ℝ:=
  let K0:=globalPhysicalKeyRoster.card
  let S0:=Fintype.card (SignedSlot (Slot N.val))
  Real.exp (3/8)*(max 1 (‖β‖/β.re))^((Fintype.card (Link N.val×Fin 3):ℝ)/2)*
    Vcap^K0*Scap^(3*K0+2*S0+6)*(Xcap*Real.exp ((2+8*max 0 Kc)*Xcap))^K0

theorem actualExplicitMasterCanonicalR0CfinJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (ρ c Kc ac Vcap Scap Xcap:ℝ)(hBandη:0<C.η)(hBandK:0<C.K)
    (hβ:0<β.re)(hc:0≤c)(ha:0≤ac)
    (hRare:6*Kc≤(δRare*standardScale/2)^2/2)
    (hRank:∀k:Key,actualCrossPrimaryMasterKeyJan02 seedIso regionNameIso globalTicket.val k∈globalPhysicalKeyRoster)
    (hStrict:globalOrder.Pairwise (fun a b=>globalPhysicalKeyRank
      (actualCrossPrimaryMasterKeyJan02 seedIso regionNameIso globalTicket.val a)<
      globalPhysicalKeyRank (actualCrossPrimaryMasterKeyJan02 seedIso regionNameIso globalTicket.val b)))
    (hVcap:1≤Vcap)(hScap:1≤Scap)(hXcap:1≤Xcap)
    (hV:∀q,0≤actualExplicitMasterLocalCurrentUniformPriceJan02 anchor σ ls χHard χOut CLout dOut q)
    (hV1:∀q,actualExplicitMasterLocalCurrentUniformPriceJan02 anchor σ ls χHard χOut CLout dOut q≤Vcap)
    (hS:∀s∈actualExplicitMasterLocalWeightedStaticScoreCapsJan02 anchor σ ls ρ
      (actualExplicitMasterStaticPriorRolePriceJan02 actualExplicitMasterHistoricalGroupedCapJan02)
      (actualExplicitMasterStaticNineCapJan02 anchor σ
        (actualExplicitMasterUniformWickBoundsFromSourceJan02 anchor σ hBandη hBandK))
      (actualExplicitMasterStaticPostGraphCapJan02 anchor σ)
      (actualExplicitMasterStaticPostScalarCapJan02 anchor σ),0≤s∧s≤Scap)
    (hX:∀g,0≤actualExplicitMasterLocalRatioXJan02 anchor σ ls g∧
      actualExplicitMasterLocalRatioXJan02 anchor σ ls g≤Xcap):
    actualExplicitMasterCanonicalResolvedRootPriceJan02 anchor σ ls ρ c Kc ac hBandη hBandK≤
      actualExplicitMasterPresectorCfinJan02 Vcap Scap Xcap Kc:=by
  classical
  let A:=Aσ anchor σ
  let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
  let sc:=actualExplicitMasterLocalWeightedStaticScoreCapsJan02 anchor σ ls ρ
    (actualExplicitMasterStaticPriorRolePriceJan02 actualExplicitMasterHistoricalGroupedCapJan02)
    (actualExplicitMasterStaticNineCapJan02 anchor σ
      (actualExplicitMasterUniformWickBoundsFromSourceJan02 anchor σ hBandη hBandK))
    (actualExplicitMasterStaticPostGraphCapJan02 anchor σ)
    (actualExplicitMasterStaticPostScalarCapJan02 anchor σ)
  let vs:=actualExplicitMasterCurrentR0ListJan02 anchor σ ls
  let xs:=actualExplicitMasterRatioR0ListJan02 anchor σ ls
  let owner:=∏o∈actualExplicitMasterLocalOwnersJan02 anchor σ ls,
      Real.exp (-β.re*c*v.t^2*(nativeOwnerCount OG.sites OG.r o:ℝ)/2)
  let rare:=Real.exp ((2*ac*Kc*(3:ℝ)-ac*(δRare*standardScale/2)^2)*
      ((actualExplicitMasterRareLinkSetJan02 σ p).card:ℝ)/4)
  let phase:=(‖β‖/β.re)^((Fintype.card A.used:ℝ)/2)
  let phaseCap:=(max 1 (‖β‖/β.re))^((Fintype.card (Link N.val×Fin 3):ℝ)/2)
  have hv:∀x∈vs,0≤x∧x≤Vcap:=by
    intro x hx
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hx
    split
    · exact ⟨hV _,hV1 _⟩
    · exact ⟨le_rfl,by linarith⟩
  have hx:∀x∈xs,0≤x∧x≤Xcap:=by
    intro x hx
    obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hx
    exact hX g
  have hOwner:0≤owner∧owner≤1:=by
    constructor
    · exact Finset.prod_nonneg (fun _ _=>Real.exp_nonneg _)
    · apply Finset.prod_le_one
      · intro z hz; positivity
      · intro z hz
        apply Real.exp_le_one_iff.mpr
        have h:0≤β.re*c*v.t^2*(nativeOwnerCount OG.sites OG.r z:ℝ):=by positivity
        linarith
  have hRare1:0≤rare∧rare≤1:=by
    constructor
    · exact Real.exp_nonneg _
    · apply Real.exp_le_one_iff.mpr
      have h:2*ac*Kc*(3:ℝ)-ac*(δRare*standardScale/2)^2≤0:=by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr (show 6*Kc≤(δRare*standardScale/2)^2 by nlinarith [sq_nonneg (δRare*standardScale/2)]))]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)) (by norm_num)
  have hK0:=actualExplicitMasterGlobalOrderFixedCardLeJan02 hRank hStrict
  have hc0:=actualExplicitMasterOneStageR0CountsJan02 anchor σ ls
  have hS0:=actualExplicitMasterR0ScoreLengthJan02 anchor σ ls ρ
    (actualExplicitMasterStaticPriorRolePriceJan02 actualExplicitMasterHistoricalGroupedCapJan02)
    (actualExplicitMasterStaticNineCapJan02 anchor σ
      (actualExplicitMasterUniformWickBoundsFromSourceJan02 anchor σ hBandη hBandK))
    (actualExplicitMasterStaticPostGraphCapJan02 anchor σ)
    (actualExplicitMasterStaticPostScalarCapJan02 anchor σ)
  have hScLen:sc.length≤3*globalPhysicalKeyRoster.card+2*Fintype.card (SignedSlot (Slot N.val))+6:=by
    change sc.length≤3*globalOrder.length+2*Fintype.card (SignedSlot (Slot N.val))+6 at hS0
    omega
  have hsc0:0≤sc.prod:=List.prod_nonneg (fun s hs=>(hS s hs).1)
  have hFin:=actualPresectorCanonicalRealR0CapJan02 phase phaseCap owner rare vs sc xs
    Vcap Scap Xcap Kc globalPhysicalKeyRoster.card
    (3*globalPhysicalKeyRoster.card+2*Fintype.card (SignedSlot (Slot N.val))+6) globalPhysicalKeyRoster.card
    (actualExplicitMasterCfinPhaseCapJan02 anchor σ hβ) hOwner hRare1 hVcap hScap hXcap
    hv hS hx (hc0.1.trans hK0) hScLen (hc0.2.trans hK0)
  have hPrice:actualExplicitMasterCanonicalResolvedRootPriceJan02 anchor σ ls ρ c Kc ac hBandη hBandK=
      Real.exp (3/8)*phase*owner*vs.prod*sc.prod*
        (xs.map (fun x=>x*Real.exp ((2+8*Kc)*x))).prod*rare:=by
    rw [actualExplicitMasterCanonicalRootRealProductJan02 anchor σ ls ρ c Kc ac hBandη hBandK hβ hV hsc0]
    dsimp only
    change phase*(owner*actualExplicitMasterLocalBasePriceJan02 anchor σ ls
      (actualExplicitMasterLocalCurrentUniformPriceJan02 anchor σ ls χHard χOut CLout dOut))*
        (∏g,actualExplicitMasterLocalRatioXJan02 anchor σ ls g)*
        Real.exp ((2+8*Kc)*(∑g,actualExplicitMasterLocalRatioXJan02 anchor σ ls g))*
        rare*sc.prod*Real.exp (3/8)=_
    unfold vs xs
    rw [actualExplicitMasterCurrentR0ListProdJan02 anchor σ ls,
      actualExplicitMasterRatioR0ListProdJan02 anchor σ ls Kc,
      actualExplicitMasterLocalRatioRootProductExactJan02 anchor σ ls Kc]
    ring
  rw [hPrice]
  exact hFin

