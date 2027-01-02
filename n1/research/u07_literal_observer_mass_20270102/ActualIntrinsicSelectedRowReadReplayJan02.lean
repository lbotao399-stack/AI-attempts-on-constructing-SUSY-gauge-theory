import ActualMandatoryAffineReplayJan02
import ActualOldActualAffineOffsetReadAgreement432
import B7ActualOldCrossCompletionAffineReadAgreement432
import ActualIntrinsicNativeUsedCoordinateReplayJan02

/-! Exact local numerical original selected affine L and offset
replay on actual held charts across different selected seed
completions. Exposed original Qcopy is not silently replaced
by an unrelated copied predictor. Original physical row
read agreements and actual retained frozen-vector source
suffice; no matrix-level equality premise. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Key I J Seed Seed':Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J]
 [Fintype Seed][Fintype Seed']
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "F"=>RegisteredFace N.val
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Row"=>ActualOldAllChannelInputRow432 N M
variable (P:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
local notation "C"=>P.common
local notation "Tree"=>actualOldOrdinaryForestTreeMask432 C.forest
variable (V V':Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (T':ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V')
variable (v:ActualPhysicalRowScalars)(cut:ℕ)(Qcopy Qcopy':Config M.val)
local notation "U"=>actualOldOrdinaryCopiedField432 N C.gaugeStep.L V
local notation "U'"=>actualOldOrdinaryCopiedField432 N C.gaugeStep.L V'
local notation "Us" h=>actualOldOrdinarySignedCopyNative432 C.gaugeStep C.cutF V h
local notation "Us'" h=>actualOldOrdinarySignedCopyNative432 C.gaugeStep C.cutF V' h
local notation "W" h=>actualOldOrdinarySignedNativeField432 M C.cutC V h
local notation "W'" h=>actualOldOrdinarySignedNativeField432 M C.cutC V' h
local notation "Q" h=>actualOldOrdinarySignedNativeField432 M C.cutC Qcopy h
local notation "Q'" h=>actualOldOrdinarySignedNativeField432 M C.cutC Qcopy' h
local notation "Hist"=>actualOldDiagonalHistory432 C.gaugeHs

/-- Qcopy-independent actual original weighted L formula
re-enters the existing exact original local copied L proof.
The protected noise DQ bond record is the actual same
local registered root geometry, not an independent L entry. -/
theorem actualIntrinsicRawLQReadReplayJan02(a:Row)(q:Col)
    (hD:∀b c,a.2=.inr (b,c)→T.bond a.1 b=T'.bond a.1 b)
    (hcopy:∀e∈(actualOldAffineLRead432 T cut a q).copied,U e=U' e):
    actualExplicitRawLQJan02 P V T v cut Qcopy a q=
      actualExplicitRawLQJan02 P V' T' v cut Qcopy' a q:=by
  classical
  have hpot:actualOldAffinePotentialPhysical432 T cut a=actualOldAffinePotentialPhysical432 T' cut a:=by
    rcases a with ⟨h,a⟩
    rcases a with p|b
    · rfl
    · rcases b with ⟨b,c⟩
      unfold actualOldAffinePotentialPhysical432 ActualOldOrdinarySharedReferenceTable432.physicalDQReads
        ActualOldOrdinarySharedReferenceTable432.referenceDQReads
      rw [hD b c rfl]
  by_cases hq:q.1∈actualOldAffinePotentialPhysical432 T cut a
  · have hqread:U q.1=U' q.1:=hcopy q.1 (by simp [actualOldAffineLRead432,hq])
    rcases a with ⟨h,a⟩
    rcases a with p|b
    · rcases p with ⟨f,i,c⟩
      by_cases hi:i=0
      · have hface:∀e∈routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)),
            Us h e=Us' h e:=by
          intro e he
          apply actualOldCopiedSignedReadEq432 h e
          exact hcopy _ (by simp [actualOldAffineLRead432,hq,hi,
            Finset.mem_image.mpr ⟨e,(by rw [←actualOldSelectedFaceRouteReadsEq432];exact List.mem_toFinset.mpr he),rfl⟩])
        have hdf:=actualOldPhysicalDFReadEq432 U U' (Us h) (Us' h) C.cutF h f c q hqread hface
        simpa [actualExplicitRawLQJan02,hi,actualOldAllChannelPhysicalDF432] using
          congrArg (fun t:ℝ=>Real.sqrt (1/384:ℝ)*(Real.sqrt C.row.cdfine*t)) hdf
      · unfold actualExplicitRawLQJan02
        simp only [hi,if_false]
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu:actualOldSameLevelPossible432 cut f.1 u.1.1
        · by_cases hqu:q.1∈(actualOldRegisteredFaceReads432 u.1).image (actualOldOrdinarySignedNativeStored432 C.cutF h)
          · have hreads:∀e∈actualOldSameLevelEntryReads432 cut f.1 u.1.1∪actualOldRegisteredFaceReads432 u.1,
                Us h e=Us' h e:=by
              intro e he
              apply actualOldCopiedSignedReadEq432 h e
              apply hcopy
              unfold actualOldAffineLRead432
              simp only [hq,if_true,hi,if_false]
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨u.1,by simp [hu,hqu],Finset.mem_image.mpr ⟨e,he,rfl⟩⟩)
            have he:=actualOldSameLevelEntryReadEq432
              (restrictActualRealMomentum (actualEllSymbol (Hist) C.row.σfine C.row.cdfine C.row.fineRoot))
              (Us h) (Us' h) cut f.1 u.1.1 f.2 u.1.2 c u.2
              (fun e he=>hreads e (Finset.mem_union_left _ he))
            have hdf:=actualOldPhysicalDFReadEq432 U U' (Us h) (Us' h) C.cutF h u.1 u.2 q hqread
              (fun e he=>hreads e (Finset.mem_union_right _ (by
                rw [←actualOldSelectedFaceRouteReadsEq432];exact List.mem_toFinset.mpr he)))
            exact congrArg₂ (·*·) he hdf
          · rw [actualOldPhysicalDFOutside432 h u.1 u.2 q hqu,
              actualOldPhysicalDFOutside432 (V:=V') h u.1 u.2 q hqu,mul_zero,mul_zero]
        · have hz:=actualOldSameLevelStructuralZero432
            (restrictActualRealMomentum (actualEllSymbol (Hist) C.row.σfine C.row.cdfine C.row.fineRoot))
            (Us h) cut f.1 u.1.1 f.2 u.1.2 c u.2 hu
          have hz':=actualOldSameLevelStructuralZero432
            (restrictActualRealMomentum (actualEllSymbol (Hist) C.row.σfine C.row.cdfine C.row.fineRoot))
            (Us' h) cut f.1 u.1.1 f.2 u.1.2 c u.2 hu
          change actualCanonicalGaugeCoefficient _ (Us h) cut f.1 u.1.1 f.2 u.1.2 c u.2*_=actualCanonicalGaugeCoefficient _ (Us' h) cut f.1 u.1.1 f.2 u.1.2 c u.2*_
          rw [hz,hz',zero_mul,zero_mul]
    · rcases b with ⟨b,c⟩
      have hreads:∀e∈actualOldDirectReferenceDQReads432 N (T.bond h b),Us h e=Us' h e:=by
        intro e he
        apply actualOldCopiedSignedReadEq432 h e
        apply hcopy
        simp only [actualOldAffineLRead432,hq,if_true]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
      have hdf:=actualOldPhysicalDQReadEq432 U U' (Us h) (Us' h) C.cutF h (T.bond h b) c q hqread hreads
      unfold actualExplicitRawLQJan02 ActualOldOrdinarySharedReferenceTable432.physicalDQ
        ActualOldOrdinarySharedReferenceTable432.referenceDQ
      rw [←hD b c rfl,hdf]
  · rw [actualExplicitRawLQOutsideJan02 P V T v cut Qcopy a q hq,
      actualExplicitRawLQOutsideJan02 P V' T' v cut Qcopy' a q (by simpa [←hpot] using hq)]


/-- Selected protected DQ numerical equality, not whole minimizer record equality. -/
theorem actualIntrinsicRawLQProtectedDQReplayJan02(a:Row)(q:Col)
    (hpot:actualOldAffinePotentialPhysical432 T cut a=
      actualOldAffinePotentialPhysical432 T' cut a)
    (hDQ:∀b c,a.2=.inr (b,c)→T.physicalDQ a.1 b c q=T'.physicalDQ a.1 b c q)
    (hcopy:∀e∈(actualOldAffineLRead432 T cut a q).copied,U e=U' e):
    actualExplicitRawLQJan02 P V T v cut Qcopy a q=
      actualExplicitRawLQJan02 P V' T' v cut Qcopy' a q:=by
  classical
  by_cases hq:q.1∈actualOldAffinePotentialPhysical432 T cut a
  · have hqread:U q.1=U' q.1:=hcopy q.1 (by simp [actualOldAffineLRead432,hq])
    rcases a with ⟨h,a⟩
    rcases a with p|b
    · rcases p with ⟨f,i,c⟩
      by_cases hi:i=0
      · have hface:∀e∈routeStoredLinks f.1 (nativeSelectedFaceRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)),
            Us h e=Us' h e:=by
          intro e he
          apply actualOldCopiedSignedReadEq432 h e
          exact hcopy _ (by simp [actualOldAffineLRead432,hq,hi,
            Finset.mem_image.mpr ⟨e,(by rw [←actualOldSelectedFaceRouteReadsEq432];exact List.mem_toFinset.mpr he),rfl⟩])
        have hdf:=actualOldPhysicalDFReadEq432 U U' (Us h) (Us' h) C.cutF h f c q hqread hface
        simpa [actualExplicitRawLQJan02,hi,actualOldAllChannelPhysicalDF432] using
          congrArg (fun t:ℝ=>Real.sqrt (1/384:ℝ)*(Real.sqrt C.row.cdfine*t)) hdf
      · unfold actualExplicitRawLQJan02
        simp only [hi,if_false]
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu:actualOldSameLevelPossible432 cut f.1 u.1.1
        · by_cases hqu:q.1∈(actualOldRegisteredFaceReads432 u.1).image (actualOldOrdinarySignedNativeStored432 C.cutF h)
          · have hreads:∀e∈actualOldSameLevelEntryReads432 cut f.1 u.1.1∪actualOldRegisteredFaceReads432 u.1,
                Us h e=Us' h e:=by
              intro e he
              apply actualOldCopiedSignedReadEq432 h e
              apply hcopy
              unfold actualOldAffineLRead432
              simp only [hq,if_true,hi,if_false]
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨u.1,by simp [hu,hqu],Finset.mem_image.mpr ⟨e,he,rfl⟩⟩)
            have he:=actualOldSameLevelEntryReadEq432
              (restrictActualRealMomentum (actualEllSymbol (Hist) C.row.σfine C.row.cdfine C.row.fineRoot))
              (Us h) (Us' h) cut f.1 u.1.1 f.2 u.1.2 c u.2
              (fun e he=>hreads e (Finset.mem_union_left _ he))
            have hdf:=actualOldPhysicalDFReadEq432 U U' (Us h) (Us' h) C.cutF h u.1 u.2 q hqread
              (fun e he=>hreads e (Finset.mem_union_right _ (by
                rw [←actualOldSelectedFaceRouteReadsEq432];exact List.mem_toFinset.mpr he)))
            exact congrArg₂ (·*·) he hdf
          · rw [actualOldPhysicalDFOutside432 h u.1 u.2 q hqu,
              actualOldPhysicalDFOutside432 (V:=V') h u.1 u.2 q hqu,mul_zero,mul_zero]
        · have hz:=actualOldSameLevelStructuralZero432
            (restrictActualRealMomentum (actualEllSymbol (Hist) C.row.σfine C.row.cdfine C.row.fineRoot))
            (Us h) cut f.1 u.1.1 f.2 u.1.2 c u.2 hu
          have hz':=actualOldSameLevelStructuralZero432
            (restrictActualRealMomentum (actualEllSymbol (Hist) C.row.σfine C.row.cdfine C.row.fineRoot))
            (Us' h) cut f.1 u.1.1 f.2 u.1.2 c u.2 hu
          change actualCanonicalGaugeCoefficient _ (Us h) cut f.1 u.1.1 f.2 u.1.2 c u.2*_=actualCanonicalGaugeCoefficient _ (Us' h) cut f.1 u.1.1 f.2 u.1.2 c u.2*_
          rw [hz,hz',zero_mul,zero_mul]
    · rcases b with ⟨b,c⟩
      unfold actualExplicitRawLQJan02
      rw [hDQ b c rfl]
  · rw [actualExplicitRawLQOutsideJan02 P V T v cut Qcopy a q hq,
      actualExplicitRawLQOutsideJan02 P V' T' v cut Qcopy' a q (by simpa [←hpot] using hq)]


/-- Compare the exposed actual copied offset using the
literal original registered EAll/pull argument packets. In
the noise row, read the SAME original local Qcopy field
rather than a newly selected or globally normalized predictor. -/
theorem actualIntrinsicRawOffsetQReadReplayJan02(a:Row)
    (hcopy:∀e∈(actualOldAffineOffsetRead432 (step:=C.gaugeStep) (cutF:=C.cutF) C.cutC cut v.tc v.rsel a).copied,
      U e=U' e)
    (hheld:∀e∈(actualOldAffineOffsetRead432 (step:=C.gaugeStep) (cutF:=C.cutF) C.cutC cut v.tc v.rsel a).held,
      V e=V' e)
    (hQ:∀e∈(actualOldAffineOffsetRead432 (step:=C.gaugeStep) (cutF:=C.cutF) C.cutC cut v.tc v.rsel a).qbar,
      Qcopy e=Qcopy' e):
    actualExplicitRawOffsetQJan02 P V v cut Qcopy a=
      actualExplicitRawOffsetQJan02 P V' v cut Qcopy' a:=by
  classical
  let A0:=actualOldReadUnion432 (actualOldEAllRead432 cut a.2)
    (actualOldPullRead432 C.gaugeStep cut v.tc v.rsel a.2)
  have ha:ActualOldPacketAgreement432 (Us a.1) (Us' a.1) (Us a.1) (Us' a.1)
      (W a.1) (W' a.1) (Q a.1) (Q' a.1) A0:=by
    constructor
    · intro e he
      apply actualOldCopiedSignedReadEq432 a.1 e
      exact hcopy _ (Finset.mem_image.mpr ⟨e,Finset.mem_union_left _ he,rfl⟩)
    · intro e he
      apply actualOldCopiedSignedReadEq432 a.1 e
      exact hcopy _ (Finset.mem_image.mpr ⟨e,Finset.mem_union_right _ he,rfl⟩)
    · intro e he
      have hh:=hheld _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
      rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432,hh]
    · intro e he
      have hh:=hQ _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
      rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432,hh]
  have he:=actualOldRegisteredEAllReadEq432 (Us a.1) (Us' a.1) (Us a.1) (Us' a.1)
    (W a.1) (W' a.1) (Q a.1) (Q' a.1) Hist C.gaugeStep C.row v cut a.2
    (actualOldPacketAgreeUnionLeft432 _ _ _ _ _ _ _ _ _ _ ha)
  have hp:=actualOldRegisteredPullReadEq432 (Us a.1) (Us' a.1) (Us a.1) (Us' a.1)
    (W a.1) (W' a.1) (Q a.1) (Q' a.1) Hist C.gaugeStep C.row v cut a.2
    (actualOldPacketAgreeUnionRight432 _ _ _ _ _ _ _ _ _ _ ha)
  rcases a with ⟨h,a⟩
  cases a <;> exact congrArg (fun t:ℝ=>Real.sqrt (1/384:ℝ)*t) (congrArg₂ (·-·) he hp)

variable (sites:Seed→Finset (NativeSite M.val))(sites':Seed'→Finset (NativeSite M.val))
variable (r:ℝ)(UF UF':Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A"=>actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen Qcopy
local notation "A'"=>actualExplicitSelectedRowsQJan02 P V' T' v cut sites' r UF' dchart cfrozen χfrozen Qcopy'
local notation "sel" a=>(match a.2 with
  | .inl (f,_,_)=>actualOldOrdinarySelectFine432 (step:=C.gaugeStep) (cutF:=C.cutF) sites r Tree cut a.1 f
  | .inr (b,_)=>actualOldOrdinarySelectNoise432 T sites r Tree a.1 b)
local notation "sel'" a=>(match a.2 with
  | .inl (f,_,_)=>actualOldOrdinarySelectFine432 (step:=C.gaugeStep) (cutF:=C.cutF) sites' r Tree cut a.1 f
  | .inr (b,_)=>actualOldOrdinarySelectNoise432 T' sites' r Tree a.1 b)

/-- Actual per-entry selected L replay on a true physical
window. Selected-row test is on the full original possible
physical input roster. The outside-potential proof makes
nonincident row values exactly zero, irrespective of their
unqueried selected bit. -/
theorem actualIntrinsicSelectedLReadReplayJan02(a:Row)(q:Col)
    (hpot:actualOldAffinePotentialPhysical432 T cut a=
      actualOldAffinePotentialPhysical432 T' cut a)
    (hsel:q.1∈actualOldAffinePotentialPhysical432 T cut a→sel a=sel' a)
    (hl:q.1∈actualOldAffinePotentialPhysical432 T cut a→
      actualExplicitRawLQJan02 P V T v cut Qcopy a q=
      actualExplicitRawLQJan02 P V' T' v cut Qcopy' a q):
    A.L a q=A'.L a q:=by
  by_cases hq:q.1∈actualOldAffinePotentialPhysical432 T cut a
  · unfold actualExplicitSelectedRowsQJan02
    rw [hsel hq,hl hq]
  · rw [actualExplicitSelectedLQOutsideJan02 P V T v cut Qcopy sites r UF dchart cfrozen χfrozen a q hq,
      actualExplicitSelectedLQOutsideJan02 P V' T' v cut Qcopy' sites' r UF' dchart cfrozen χfrozen a q
        (by rw [←hpot];exact hq)]

local notation "fV"=>actualOldOrdinaryFrozenVec432 N M C.gaugeStep.L sites r Tree
  (actualOldRawFrozenLogVec432 U UF dchart cfrozen v.t χfrozen)
local notation "fV'"=>actualOldOrdinaryFrozenVec432 N M C.gaugeStep.L sites' r Tree
  (actualOldRawFrozenLogVec432 U' UF' dchart cfrozen v.t χfrozen)

/-- The actual original selected offset includes every
frozen physical linear input, even if it does not appear
in the sampled Used columns. Replay the exact complete F
packet on the same original copied and local Qcopy sources.
Outside the physical possible support both L entries vanish;
non-frozen arguments in the support give zero frozen-vector
entries on both actual masks. -/
theorem actualIntrinsicSelectedFReadReplayJan02(a:Row)
    (hD:∀b c,a.2=.inr (b,c)→T.bond a.1 b=T'.bond a.1 b)
    (hsel:sel a=sel' a)
    (hfr:∀e∈actualOldAffinePotentialPhysical432 T cut a,
      actualFrozenLink sites C.gaugeStep.L r Tree e=
        actualFrozenLink sites' C.gaugeStep.L r Tree e)
    (hcopy:∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).copied,U e=U' e)
    (hheld:∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).held,V e=V' e)
    (hUF:∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).frozen,UF e=UF' e)
    (hQ:∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).qbar,Qcopy e=Qcopy' e):
    A.f a=A'.f a:=by
  classical
  let off:=actualOldAffineOffsetRead432 (step:=C.gaugeStep) (cutF:=C.cutF) C.cutC cut v.tc v.rsel a
  have hoff:=actualIntrinsicRawOffsetQReadReplayJan02 P V V' v cut Qcopy Qcopy' a
    (fun e he=>hcopy e (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,off,he]))
    (fun e he=>hheld e (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,off,he]))
    (fun b hb=>hQ b (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,off,hb]))
  have hpot:actualOldAffinePotentialPhysical432 T cut a=actualOldAffinePotentialPhysical432 T' cut a:=by
    rcases a with ⟨h,a⟩
    rcases a with p|b
    · rfl
    · rcases b with ⟨b,c⟩
      unfold actualOldAffinePotentialPhysical432 ActualOldOrdinarySharedReferenceTable432.physicalDQReads
        ActualOldOrdinarySharedReferenceTable432.referenceDQReads
      rw [hD b c rfl]
  have hsum:(∑q:Col,actualExplicitRawLQJan02 P V T v cut Qcopy a q*fV q)=
    ∑q:Col,actualExplicitRawLQJan02 P V' T' v cut Qcopy' a q*fV' q:=by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq:q.1∈actualOldAffinePotentialPhysical432 T cut a
    · by_cases hz:actualFrozenLink sites C.gaugeStep.L r Tree q.1=true
      · have hfp:q.1∈actualOldAffineFrozenPotential432 T cut sites r Tree a:=
          Finset.mem_filter.mpr ⟨hq,by simpa using hz⟩
        have hu:U q.1=U' q.1:=hcopy q.1 (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,hfp])
        have hf:=hUF q.1 (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,hfp])
        have hL:=actualIntrinsicRawLQReadReplayJan02 P V V' T T' v cut Qcopy Qcopy' a q hD
          (fun e he=>hcopy e (by
            unfold actualOldAffineFRead432 actualOldAffinePacketUnion432 actualOldAffinePacketBiUnion432
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨q,Finset.mem_product.mpr ⟨hfp,Finset.mem_univ _⟩,he⟩)))))
        have hfv:fV q=fV' q:=by
          unfold actualOldOrdinaryFrozenVec432 actualOldRawFrozenLogVec432
          rw [hfr q.1 hq,hu,hf]
        rw [hL,hfv]
      · have hz':¬actualFrozenLink sites' C.gaugeStep.L r Tree q.1=true:=by
          rw [←hfr q.1 hq]
          exact hz
        simp [actualOldOrdinaryFrozenVec432,hz,hz']
    · rw [actualExplicitRawLQOutsideJan02 P V T v cut Qcopy a q hq,
        actualExplicitRawLQOutsideJan02 P V' T' v cut Qcopy' a q
          (by rw [←hpot];exact hq),zero_mul,zero_mul]
  unfold actualExplicitSelectedRowsQJan02
  rw [hsel,hoff,hsum]

/-- Offset replay with only actual frozen numerical DQ on the selected physical row. -/
theorem actualIntrinsicSelectedFProtectedDQReplayJan02(a:Row)
    (hpot:actualOldAffinePotentialPhysical432 T cut a=
      actualOldAffinePotentialPhysical432 T' cut a)
    (hDQ:∀q:Col,q.1∈actualOldAffinePotentialPhysical432 T cut a→
      actualFrozenLink sites C.gaugeStep.L r Tree q.1=true→
      ∀b c,a.2=.inr (b,c)→T.physicalDQ a.1 b c q=T'.physicalDQ a.1 b c q)
    (hsel:sel a=sel' a)
    (hfr:∀e∈actualOldAffinePotentialPhysical432 T cut a,
      actualFrozenLink sites C.gaugeStep.L r Tree e=
        actualFrozenLink sites' C.gaugeStep.L r Tree e)
    (hcopy:∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).copied,U e=U' e)
    (hheld:∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).held,V e=V' e)
    (hUF:∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).frozen,UF e=UF' e)
    (hQ:∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).qbar,Qcopy e=Qcopy' e):
    A.f a=A'.f a:=by
  classical
  let off:=actualOldAffineOffsetRead432 (step:=C.gaugeStep) (cutF:=C.cutF) C.cutC cut v.tc v.rsel a
  have hoff:=actualIntrinsicRawOffsetQReadReplayJan02 P V V' v cut Qcopy Qcopy' a
    (fun e he=>hcopy e (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,off,he]))
    (fun e he=>hheld e (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,off,he]))
    (fun b hb=>hQ b (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,off,hb]))
  have hsum:(∑q:Col,actualExplicitRawLQJan02 P V T v cut Qcopy a q*fV q)=
    ∑q:Col,actualExplicitRawLQJan02 P V' T' v cut Qcopy' a q*fV' q:=by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq:q.1∈actualOldAffinePotentialPhysical432 T cut a
    · by_cases hz:actualFrozenLink sites C.gaugeStep.L r Tree q.1=true
      · have hfp:q.1∈actualOldAffineFrozenPotential432 T cut sites r Tree a:=
          Finset.mem_filter.mpr ⟨hq,by simpa using hz⟩
        have hu:U q.1=U' q.1:=hcopy q.1 (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,hfp])
        have hf:=hUF q.1 (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,hfp])
        have hL:=actualIntrinsicRawLQProtectedDQReplayJan02 P V V' T T' v cut Qcopy Qcopy' a q hpot (hDQ q hq hz)
          (fun e he=>hcopy e (by
            unfold actualOldAffineFRead432 actualOldAffinePacketUnion432 actualOldAffinePacketBiUnion432
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨q,Finset.mem_product.mpr ⟨hfp,Finset.mem_univ _⟩,he⟩)))))
        have hfv:fV q=fV' q:=by
          unfold actualOldOrdinaryFrozenVec432 actualOldRawFrozenLogVec432
          rw [hfr q.1 hq,hu,hf]
        rw [hL,hfv]
      · have hz':¬actualFrozenLink sites' C.gaugeStep.L r Tree q.1=true:=by
          rw [←hfr q.1 hq]
          exact hz
        simp [actualOldOrdinaryFrozenVec432,hz,hz']
    · rw [actualExplicitRawLQOutsideJan02 P V T v cut Qcopy a q hq,
        actualExplicitRawLQOutsideJan02 P V' T' v cut Qcopy' a q
          (by rw [←hpot];exact hq),zero_mul,zero_mul]
  unfold actualExplicitSelectedRowsQJan02
  rw [hsel,hoff,hsum]

/-- Exact original selected-row Boolean from the full
actual physical possible argument mask, even across
different selected seed subtypes. -/
theorem actualIntrinsicSelectedRowMaskReplayJan02(a:Row)
    (hD:∀b c,a.2=.inr (b,c)→T.bond a.1 b=T'.bond a.1 b)
    (hA:∀e∈actualOldAffinePotentialPhysical432 T cut a,
      actualActiveLink sites C.gaugeStep.L r Tree e=
        actualActiveLink sites' C.gaugeStep.L r Tree e):
    sel a=sel' a:=
  actualOldCrossAffineRowSelectionEq432 T T' cut sites sites' r Tree Tree a hD hA

/-- Actual selected mask uses structural potential only, not selected Borel log equality. -/
theorem actualIntrinsicSelectedRowMaskFromPotentialJan02(a:Row)
    (hpot:actualOldAffinePotentialPhysical432 T cut a=
      actualOldAffinePotentialPhysical432 T' cut a)
    (hA:∀e∈actualOldAffinePotentialPhysical432 T cut a,
      actualActiveLink sites C.gaugeStep.L r Tree e=
        actualActiveLink sites' C.gaugeStep.L r Tree e):
    sel a=sel' a:=by
  rcases a with ⟨h,a⟩
  rcases a with p|b
  · exact actualOldCrossCompletionSelectedRowEq432 N M C.gaugeStep.L r sites sites' Tree Tree
      _ _ p.1 rfl hA
  · rcases b with ⟨b,c⟩
    unfold actualOldOrdinarySelectNoise432
    exact actualOldCrossCompletionSelectedRowEq432 N M C.gaugeStep.L r sites sites' Tree Tree
      _ _ b hpot hA

variable (patch:Finset Col)
/-- Per original *possible touching* row, the actual full
mask and protected root/coarse/frozen read registry is
required. No requirement to compare any outside row's
numeric offset or an inactive column's raw L. -/
structure ActualIntrinsicWindowRowSourceReplayJan02 where
  potentialLocal:∀a:Row,∀x∈patch,
    x.1∈actualOldAffinePotentialPhysical432 T cut a↔
      x.1∈actualOldAffinePotentialPhysical432 T' cut a
  bond:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→
    ∀b c,a.2=.inr (b,c)→T.bond a.1 b=T'.bond a.1 b
  mask:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→
    ∀e∈actualOldAffinePotentialPhysical432 T cut a,
      actualActiveLink sites C.gaugeStep.L r Tree e=
        actualActiveLink sites' C.gaugeStep.L r Tree e
  frozen:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→
    ∀e∈actualOldAffinePotentialPhysical432 T cut a,
      actualFrozenLink sites C.gaugeStep.L r Tree e=
        actualFrozenLink sites' C.gaugeStep.L r Tree e
  Lcopy:∀a:Row,∀x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true→
    x.1∈actualOldAffinePotentialPhysical432 T cut a→sel a=true→
    ∀e∈(actualOldAffineLRead432 T cut a x).copied,U e=U' e
  Fcopy:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→sel a=true→
    ∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).copied,U e=U' e
  Fheld:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→sel a=true→
    ∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).held,V e=V' e
  Ffrozen:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→sel a=true→
    ∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).frozen,UF e=UF' e
  Fqbar:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→sel a=true→
    ∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).qbar,Qcopy e=Qcopy' e

variable (Hsrc:ActualIntrinsicWindowRowSourceReplayJan02 P V V' T T' v cut Qcopy Qcopy'
  sites sites' r UF UF' patch)

/-- Exactly the active-patch L antecedent needed by the
original masked Gram, discharged from actual potential and
real local physical source reads. -/
theorem actualIntrinsicWindowActiveLReplayJan02(x:Col)(hx:x∈patch)
    (ha:actualActiveLink sites C.gaugeStep.L r Tree x.1=true)(a:Row):
    A.L a x=A'.L a x:=by
  by_cases hp:x.1∈actualOldAffinePotentialPhysical432 T cut a
  · have htouch:∃u∈patch,actualActiveLink sites C.gaugeStep.L r Tree u.1=true∧
      u.1∈actualOldAffinePotentialPhysical432 T cut a:=⟨x,hx,ha,hp⟩
    have hd:=Hsrc.bond a htouch
    have hs:=actualIntrinsicSelectedRowMaskReplayJan02 P V V' T T' cut sites sites' r a hd
      (Hsrc.mask a htouch)
    by_cases hsel:sel a=true
    · have hL:=actualIntrinsicRawLQReadReplayJan02 P V V' T T' v cut Qcopy Qcopy' a x hd
        (Hsrc.Lcopy a x hx ha hp hsel)
      unfold actualExplicitSelectedRowsQJan02
      rw [hs,hL]
    · have hsel':¬sel' a=true:=by rw [←hs];exact hsel
      unfold actualExplicitSelectedRowsQJan02
      simp [hsel,hsel']
  · rw [actualExplicitSelectedLQOutsideJan02 P V T v cut Qcopy sites r UF dchart cfrozen χfrozen a x hp,
      actualExplicitSelectedLQOutsideJan02 P V' T' v cut Qcopy' sites' r UF' dchart cfrozen χfrozen a x
        (fun h=>hp ((Hsrc.potentialLocal a x hx).mpr h))]

/-- The original actual selected f antecedent is needed
only if the row contributes nonzero on an active column.
Such a witness forces actual selected row and true
physical potential; its *complete* original F read packet
was registered before observing any numeric cancellation. -/
theorem actualIntrinsicWindowOffsetReplayJan02(a:Row)
    (h:∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧A.L a x≠0):
    A.f a=A'.f a:=by
  obtain ⟨x,hx,ha,hn⟩:=h
  have hp:x.1∈actualOldAffinePotentialPhysical432 T cut a:=by
    by_contra hn'
    exact hn (actualExplicitSelectedLQOutsideJan02 P V T v cut Qcopy sites r UF dchart cfrozen χfrozen a x hn')
  have hs:sel a=true:=by
    by_contra h'
    apply hn
    unfold actualExplicitSelectedRowsQJan02
    simp [h']
  have ht:∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
      x.1∈actualOldAffinePotentialPhysical432 T cut a:=⟨x,hx,ha,hp⟩
  have hd:=Hsrc.bond a ht
  exact actualIntrinsicSelectedFReadReplayJan02 P V V' T T' v cut Qcopy Qcopy'
    sites sites' r UF UF' dchart cfrozen χfrozen a hd
    (actualIntrinsicSelectedRowMaskReplayJan02 P V V' T T' cut sites sites' r a hd (Hsrc.mask a ht))
    (Hsrc.frozen a ht) (Hsrc.Fcopy a ht hs) (Hsrc.Fheld a ht hs)
    (Hsrc.Ffrozen a ht hs) (Hsrc.Fqbar a ht hs)


/-- Actual protected source with separate active and frozen numerical DQ, but globally fixed literal route support. -/
structure ActualIntrinsicWindowProtectedRowReplayJan02 where
  potentialLocal:∀a:Row,actualOldAffinePotentialPhysical432 T cut a=
    actualOldAffinePotentialPhysical432 T' cut a
  DQactive:∀a:Row,∀q∈patch,
    actualActiveLink sites C.gaugeStep.L r Tree q.1=true→
    q.1∈actualOldAffinePotentialPhysical432 T cut a→sel a=true→
    ∀b c,a.2=.inr (b,c)→T.physicalDQ a.1 b c q=T'.physicalDQ a.1 b c q
  DQfrozen:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→sel a=true→
    ∀q:Col,q.1∈actualOldAffinePotentialPhysical432 T cut a→
    actualFrozenLink sites C.gaugeStep.L r Tree q.1=true→
    ∀b c,a.2=.inr (b,c)→T.physicalDQ a.1 b c q=T'.physicalDQ a.1 b c q
  mask:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→
    ∀e∈actualOldAffinePotentialPhysical432 T cut a,
      actualActiveLink sites C.gaugeStep.L r Tree e=
        actualActiveLink sites' C.gaugeStep.L r Tree e
  frozen:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→
    ∀e∈actualOldAffinePotentialPhysical432 T cut a,
      actualFrozenLink sites C.gaugeStep.L r Tree e=
        actualFrozenLink sites' C.gaugeStep.L r Tree e
  Lcopy:∀a:Row,∀x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true→
    x.1∈actualOldAffinePotentialPhysical432 T cut a→sel a=true→
    ∀e∈(actualOldAffineLRead432 T cut a x).copied,U e=U' e
  Fcopy:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→sel a=true→
    ∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).copied,U e=U' e
  Fheld:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→sel a=true→
    ∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).held,V e=V' e
  Ffrozen:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→sel a=true→
    ∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).frozen,UF e=UF' e
  Fqbar:∀a:Row,(∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
    x.1∈actualOldAffinePotentialPhysical432 T cut a)→sel a=true→
    ∀e∈(actualOldAffineFRead432 T C.cutC cut sites r Tree v.tc v.rsel a).qbar,Qcopy e=Qcopy' e

variable (Hpr:ActualIntrinsicWindowProtectedRowReplayJan02 P V V' T T' v cut Qcopy Qcopy'
  sites sites' r UF UF' patch)

/-- Exactly the active-patch L antecedent needed by the
original masked Gram, discharged from actual potential and
real local physical source reads. -/
theorem actualIntrinsicWindowProtectedActiveLReplayJan02(x:Col)(hx:x∈patch)
    (ha:actualActiveLink sites C.gaugeStep.L r Tree x.1=true)(a:Row):
    A.L a x=A'.L a x:=by
  by_cases hp:x.1∈actualOldAffinePotentialPhysical432 T cut a
  · have htouch:∃u∈patch,actualActiveLink sites C.gaugeStep.L r Tree u.1=true∧
      u.1∈actualOldAffinePotentialPhysical432 T cut a:=⟨x,hx,ha,hp⟩
    have hp0:=Hpr.potentialLocal a
    have hs:=actualIntrinsicSelectedRowMaskFromPotentialJan02 P V V' T T' cut sites sites' r a hp0
      (Hpr.mask a htouch)
    by_cases hsel:sel a=true
    · have hL:=actualIntrinsicRawLQProtectedDQReplayJan02 P V V' T T' v cut Qcopy Qcopy' a x hp0 (Hpr.DQactive a x hx ha hp hsel)
        (Hpr.Lcopy a x hx ha hp hsel)
      unfold actualExplicitSelectedRowsQJan02
      rw [hs,hL]
    · have hsel':¬sel' a=true:=by rw [←hs];exact hsel
      unfold actualExplicitSelectedRowsQJan02
      simp [hsel,hsel']
  · rw [actualExplicitSelectedLQOutsideJan02 P V T v cut Qcopy sites r UF dchart cfrozen χfrozen a x hp,
      actualExplicitSelectedLQOutsideJan02 P V' T' v cut Qcopy' sites' r UF' dchart cfrozen χfrozen a x
        (by rw [←Hpr.potentialLocal a];exact hp)]

/-- The original actual selected f antecedent is needed
only if the row contributes nonzero on an active column.
Such a witness forces actual selected row and true
physical potential; its *complete* original F read packet
was registered before observing any numeric cancellation. -/
theorem actualIntrinsicWindowProtectedOffsetReplayJan02(a:Row)
    (h:∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧A.L a x≠0):
    A.f a=A'.f a:=by
  obtain ⟨x,hx,ha,hn⟩:=h
  have hp:x.1∈actualOldAffinePotentialPhysical432 T cut a:=by
    by_contra hn'
    exact hn (actualExplicitSelectedLQOutsideJan02 P V T v cut Qcopy sites r UF dchart cfrozen χfrozen a x hn')
  have hs:sel a=true:=by
    by_contra h'
    apply hn
    unfold actualExplicitSelectedRowsQJan02
    simp [h']
  have ht:∃x∈patch,actualActiveLink sites C.gaugeStep.L r Tree x.1=true∧
      x.1∈actualOldAffinePotentialPhysical432 T cut a:=⟨x,hx,ha,hp⟩
  have hp0:=Hpr.potentialLocal a
  exact actualIntrinsicSelectedFProtectedDQReplayJan02 P V V' T T' v cut Qcopy Qcopy'
    sites sites' r UF UF' dchart cfrozen χfrozen a hp0 (Hpr.DQfrozen a ht hs)
    (actualIntrinsicSelectedRowMaskFromPotentialJan02 P V V' T T' cut sites sites' r a hp0 (Hpr.mask a ht))
    (Hpr.frozen a ht) (Hpr.Fcopy a ht hs) (Hpr.Fheld a ht hs)
    (Hpr.Ffrozen a ht hs) (Hpr.Fqbar a ht hs)

end
end Step17Source.Occupied.Marked
