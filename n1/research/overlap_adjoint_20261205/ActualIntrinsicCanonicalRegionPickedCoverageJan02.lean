import ActualIntrinsicCanonicalRegionFromKeepJan02

/-! Successful original local region selection covers every actual
nonempty local owner rank once. This is a parser property, not an
existence claim for a declared pad. Source candidate only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualCommonTreeGauge851 XuGap.ActualOutputBadMagnitudeCoverage851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{J:Type}[Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "FS"=>Slot N.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
variable [LinearOrder RawSeed][LinearOrder FS][LinearOrder (NativeSite M.val)]
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "T"=>S.template
local notation "C"=>T.common
variable (V:Config M.val)(v:ActualPhysicalRowScalars)(cut:ℕ)(Qcopy:Config M.val)
variable (bits:ActualIntrinsicSeedBitQueryJan02
  (F:=RegisteredFace N.val)(B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (b:ℕ)(priority:RawSeed→ℝ)(owners:Finset (Finset RawSeed))
variable (prior:ExplicitGraphState N)
variable (d0:ℝ)(χ:ℝ→ℝ)
variable (R d adDegree bareDegree tailDegree:ℕ)
local notation "fcut"=>actualCenteredFineCut N C.gaugeStep.L C.cutF
local notation "X"=>actualExplicitCopiedInputQJan02 T V v cut Qcopy actualFirstIdentityChannel432
local notation "Seed"=>↥(actualChosenSeeds bits.fineYes bits.noiseYes (actualOutputBadSites X))
local notation "sites"=>generatedSeedSites X C.gaugeStep.L
  (id:NativeSite M.val→NativeSite M.val) bits.fineYes bits.noiseYes (actualOutputBadSites X)
local notation "stencil"=>actualIntrinsicCanonicalDeclaredStencilJan02 S V v cut Qcopy bits fcut b
local notation "Regions"=>actualCorrectedOwnerRegionRosterJan02 sites b
  (Finset.univ:Finset Seed) stencil
local notation "Rank"=>Fin Regions.card
local notation "regionOf"=>actualIntrinsicCanonicalRegionOfJan02 S V v cut Qcopy bits fcut b priority
local notation "rawOwner"=>actualIntrinsicCanonicalRegionOwnerRawJan02 S V v cut Qcopy bits fcut b priority
local notation "F0"=> (⟨C.forest.root,C.forest.route,C.forest.endpoint,C.forest.rootPath⟩:CommonForest N.val)
local notation "assigned"=>actualIntrinsicAssignedFromPadJan02 X C.gaugeStep.L fcut b
  bits.fineYes bits.noiseYes (actualOutputBadSites X)
local notation "raw"=>fun e:Link N.val=>[ActualOldPhysicalRead432.raw e]
local notation "repair"=>fun e:Link N.val=>[ActualOldPhysicalRead432.incoming e]
local notation "coarse"=>fun e:Link M.val=>[ActualOldPhysicalRead432.coarse e]
local notation "assignment"=>actualIntrinsicAssignmentSiteReadsJan02 X C.gaugeStep.L fcut b
local notation "rF"=>fineReadOfOriginal N C.gaugeStep.L C.cutF
  (correctedFineRead N M C.gaugeStep.L assigned F0 raw repair assignment coarse)
local notation "rVs"=>fineReadOfOriginal N C.gaugeStep.L C.cutF repair
local notation "query"=>actualCorrectedRegionStoredQueryJan02 fcut
  (actualRegionStoredPadQuerySiteReadsJan02 X C.gaugeStep.L fcut b)
local notation "Fm"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF
  (maskFrozenFine C.gaugeStep.L (fun _=>1) (fun _=>1) (fun _=>1) assigned F0 d0 χ)
local notation "Vm"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF (fun _=>1)
local notation "Label"=>ActualIntrinsicRegionWordJan02 (S:=RawSeed)
  (ActualIntrinsicRegionSignPathJan02 T) (ActualIntrinsicRegionGraphPathJan02 T prior)


private theorem mapM_preserves_rank {α β ι:Type}
    (f:α→Option β)(a:α→ι)(b:β→ι)
    (point:∀ x y, f x=some y→b y=a x)
    (xs:List α)(ys:List β)(h:xs.mapM f=some ys):
    ys.map b=xs.map a:=by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; rfl
  | cons x xs ih =>
    cases hx:f x with
    | none => simp [List.mapM_cons,hx] at h
    | some y =>
      cases ht:xs.mapM f with
      | none => simp [List.mapM_cons,hx,ht] at h
      | some zs =>
        simp [List.mapM_cons,hx,ht] at h
        subst ys
        simp only [List.map_cons,point x y hx,ih zs ht]

theorem actualIntrinsicCanonicalRegionLabelsCoverageJan02
    (ls:List Label)(rows:List (Rank×Label))
    (h:actualIntrinsicCanonicalRegionLabelsJan02 S V v cut Qcopy bits fcut b priority owners prior ls=some rows):
    (rows.map Prod.fst).Nodup ∧ (rows.map Prod.fst).toFinset=
      actualIntrinsicCanonicalLocalRegionRanksJan02 S V v cut Qcopy bits fcut b priority owners:=by
  classical
  unfold actualIntrinsicCanonicalRegionLabelsJan02 at h
  let f:Label→Option (Rank×Label):=fun l=>do
    let j←actualIntrinsicCanonicalRegionRankDecodeJan02 S V v cut Qcopy bits fcut b priority owners prior l
    pure (j,l)
  change (do
    let rs←ls.mapM f
    let js:=rs.map Prod.fst
    if js.Nodup ∧ js.toFinset=actualIntrinsicCanonicalLocalRegionRanksJan02 S V v cut Qcopy bits fcut b priority owners
    then some (rs.mergeSort fun a b=>a.1.val≤b.1.val) else none)=some rows at h
  cases hr:ls.mapM f with
  | none => simp [hr] at h
  | some rs =>
    simp only [hr,Option.bind_some] at h
    split at h
    next hc =>
      simp only [Option.some.injEq] at h
      subst rows
      have hp:((rs.mergeSort fun a b=>a.1.val≤b.1.val).map Prod.fst)~(rs.map Prod.fst):=
        (List.mergeSort_perm rs _).map Prod.fst
      refine ⟨hp.symm.nodup hc.1,?_⟩
      rw [←hc.2]
      ext j
      simp only [List.mem_toFinset]
      exact hp.mem_iff
    next hc => simp at h

theorem actualIntrinsicCanonicalRegionPickedCoverageJan02
    (ls:List Label)
    (ps:List (ActualIntrinsicCanonicalRegionPickedJan02 S V v cut Qcopy bits b priority prior d0 χ
      R d adDegree bareDegree tailDegree))
    (h:actualIntrinsicCanonicalRegionPickedJan02 S V v cut Qcopy bits b priority owners prior d0 χ
      R d adDegree bareDegree tailDegree ls=some ps):
    (ps.map Sigma.fst).Nodup ∧ (ps.map Sigma.fst).toFinset=
      actualIntrinsicCanonicalLocalRegionRanksJan02 S V v cut Qcopy bits fcut b priority owners:=by
  classical
  unfold actualIntrinsicCanonicalRegionPickedJan02 at h
  cases hr:actualIntrinsicCanonicalRegionLabelsJan02 S V v cut Qcopy bits fcut b priority owners prior ls with
  | none => simp [hr] at h
  | some rows =>
    simp only [hr,Option.bind_some] at h
    let f:(Rank×Label)→Option (ActualIntrinsicCanonicalRegionPickedJan02 S V v cut Qcopy bits b priority prior d0 χ
      R d adDegree bareDegree tailDegree):=fun jl=>do
      let i←actualIntrinsicCanonicalRegionChoiceIndexJan02 S V v cut Qcopy bits b priority prior d0 χ
        R d adDegree bareDegree tailDegree jl.1 jl.2
      pure ⟨jl.1,i⟩
    change rows.mapM f=some ps at h
    have hm:ps.map Sigma.fst=rows.map Prod.fst:=mapM_preserves_rank f Prod.fst Sigma.fst
      (by intro x y hf
          unfold f at hf
          cases hi:actualIntrinsicCanonicalRegionChoiceIndexJan02 S V v cut Qcopy bits b priority prior d0 χ
            R d adDegree bareDegree tailDegree x.1 x.2 with
          | none => simp [hi] at hf
          | some i => simp [hi] at hf; subst y; rfl)
      rows ps h
    rw [hm]
    exact actualIntrinsicCanonicalRegionLabelsCoverageJan02 S V v cut Qcopy bits b priority owners prior ls rows hr


/-- A successful actual picked-word decoder now supplies
one selected original region word for EVERY local true
mandatory owner, including identity. Actual nonempty pad
proved from the physical center link, not a free roster. -/
theorem actualIntrinsicCanonicalPickedEveryOwnerJan02
    (hL:3≤C.gaugeStep.L)
    (o:originalFullSeedComponent851 sites (b:ℝ))
    (ho:o∈Finset.univ.image (originalFullSeedOwner851 sites (b:ℝ)))
    (hOwner:actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy bits (b:ℝ) o∈owners)
    (ls:List Label)
    (ps:List (ActualIntrinsicCanonicalRegionPickedJan02 S V v cut Qcopy bits b priority prior d0 χ
      R d adDegree bareDegree tailDegree))
    (h:actualIntrinsicCanonicalRegionPickedJan02 S V v cut Qcopy bits b priority owners prior d0 χ
      R d adDegree bareDegree tailDegree ls=some ps):
    ∃p∈ps,rawOwner p.1=actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy bits (b:ℝ) o:=by
  classical
  obtain ⟨j,hj⟩:=actualIntrinsicCanonicalEveryOwnerRegionJan02 S V v cut Qcopy bits
    fcut b priority hL o ho
  have hc:= (actualIntrinsicCanonicalRegionPickedCoverageJan02 S V v cut Qcopy bits b priority
     owners prior d0 χ R d adDegree bareDegree tailDegree ls ps h).2
  have hm:j∈actualIntrinsicCanonicalLocalRegionRanksJan02 S V v cut Qcopy bits fcut b priority owners:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm ▸ hOwner⟩
  rw [←hc] at hm
  obtain ⟨p,hp,hpj⟩:=List.mem_map.mp (List.mem_toFinset.mp hm)
  exact ⟨p,hp,hpj.symm ▸ hj⟩

end
end Step17Source.Occupied.Marked
