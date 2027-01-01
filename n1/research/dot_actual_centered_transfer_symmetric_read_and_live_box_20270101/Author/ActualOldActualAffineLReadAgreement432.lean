import ActualOldCopiedDFFieldReadAgreement432
import ActualOldNativeSignedStoredField432

/-! Exact actual old Total affine L coefficient local numerical
agreement from its structural copied physical packet. Distinct
actual protected DQ table roots must be identified by original
geometry/unique branch, not by an artificial coefficient equality.
No numerical-zero support pruning. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "Row" => ActualOldAllChannelInputRow432 N M
local notation "Col" => ActualOldFineCol432 N.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V V':Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
  (T':ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V')
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)(R:ℕ)
local notation "U" => actualOldOrdinaryCopiedField432 N step.L V
local notation "U'" => actualOldOrdinaryCopiedField432 N step.L V'
local notation "Us" => fun h=>actualOldOrdinarySignedCopyNative432 step cutF V h
local notation "Us'" => fun h=>actualOldOrdinarySignedCopyNative432 step cutF V' h

theorem actualOldCopiedSignedReadEq432(h:ActualFirstSignedChannel432)(e:Link N.val)
    (he:U (actualOldOrdinarySignedNativeStored432 cutF h e)=U' (actualOldOrdinarySignedNativeStored432 cutF h e)):
    Us h e=Us' h e:=by
  change actualOldOrdinarySignedNativeField432 N cutF U h e=
    actualOldOrdinarySignedNativeField432 N cutF U' h e
  rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432,he]

theorem actualOldSelectedFaceRouteReadsEq432(p:F):
    (routeStoredLinks p.1 (nativeSelectedFaceRoute (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))).toFinset=
      actualOldRegisteredFaceReads432 p:=by
  classical
  simp [routeStoredLinks,nativeSelectedFaceRoute,routeStoredLink,stepEnd,actualOldRegisteredFaceReads432,
    XuGap.ActualRepairMarkHaloLocality851.rawFaceReads,retreat_advance,advance_retreat,
      XuGap.ActualNativeAdditiveAxialCurl851.advance_comm,
    ←XuGap.ActualNativeSignedPathStokes948.advance_retreat_comm]

theorem actualOldPhysicalDFOutside432(h:ActualFirstSignedChannel432)(p:F)(c:Fin 3)(q:Col)
    (hq:q.1∉(actualOldRegisteredFaceReads432 p).image (actualOldOrdinarySignedNativeStored432 cutF h)):
    actualOldAllChannelPhysicalDF432 (V:=V) (step:=step) (cutF:=cutF) h p c q=0:=by
  unfold actualOldAllChannelPhysicalDF432
  apply actualOldOrdinaryPhysicalColumnOutside432 U cutF h (actualOldRegisteredFaceReads432 p) _ _ q
  · intro e d he
    apply actualNativeCurvatureJetOutside
    simpa [←actualOldSelectedFaceRouteReadsEq432 p] using he
  · exact hq

theorem actualOldActualRawLOutside432(a:Row)(q:Col)
    (hq:q.1∉actualOldAffinePotentialPhysical432 T R a):
    actualOldAllChannelRawLTotal432 T steps row v V cutC R a q=0:=by
  classical
  rcases a with ⟨h,a⟩
  rcases a with p|b
  · rcases p with ⟨f,i,c⟩
    have hf:∀g∈actualOldOrdinaryReachedFineFaces432 R f,
        q.1∉(actualOldRegisteredFaceReads432 g).image (actualOldOrdinarySignedNativeStored432 cutF h):=by
      intro g hg hqg
      obtain ⟨e,he,hq0⟩:=Finset.mem_image.mp hqg
      apply hq
      unfold actualOldAffinePotentialPhysical432 actualOldOrdinaryPhysicalFinePotential432
        actualOldOrdinaryReferenceFinePotential432
      exact Finset.mem_image.mpr ⟨e,Finset.mem_biUnion.mpr ⟨g,hg,(by
        simpa [actualOldOrdinaryFacePotential432,actualOldSelectedFaceRouteReadsEq432 g] using he)⟩,hq0⟩
    unfold actualOldAllChannelRawLTotal432
    by_cases hi:i=0
    · simp [hi,actualOldPhysicalDFOutside432 h f c q (hf f (by simp [actualOldOrdinaryReachedFineFaces432]))]
    · simp only [hi,if_false]
      suffices he:(∑u:F×Fin 3,
        (actualOldAllChannelCopiedInputTotal432 T steps row v V cutC R h).ell (f,c) u*
          actualOldAllChannelPhysicalDF432 (V:=V) (step:=step) (cutF:=cutF) h u.1 u.2 q)=0 by rw [he,mul_zero]
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu:u.1∈actualOldOrdinaryReachedFineFaces432 R f
      · rw [actualOldPhysicalDFOutside432 h u.1 u.2 q (hf _ hu),mul_zero]
      · have hz:=actualOldOrdinaryEllOutside432 _ (Us h) R f u.1 c u.2 hu
        change (actualCanonicalGaugeCoefficient _ (Us h) R f.1 u.1.1 f.2 u.1.2 c u.2)*_=_
        rw [hz,zero_mul]
  · rcases b with ⟨b,c⟩
    unfold actualOldAllChannelRawLTotal432
    have he:T.physicalDQ h b c q=0:=T.physicalDQOutside h b c q hq
    simp [he]

/-- Compare actual selected L on same structural physical
copied reads. Actual DQ protected bond records agree after
the genuine branch uniqueness and identical geometry
reentry; hD is that record identity, not a dQ numeric premise. -/
theorem actualOldActualRawLFieldReadEq432(a:Row)(q:Col)
    (hD:∀b c,a.2=.inr (b,c)→T.bond a.1 b=T'.bond a.1 b)
    (hcopy:∀e∈(actualOldAffineLRead432 T R a q).copied,U e=U' e):
    actualOldAllChannelRawLTotal432 T steps row v V cutC R a q=
      actualOldAllChannelRawLTotal432 T' steps row v V' cutC R a q:=by
  classical
  have hpot:actualOldAffinePotentialPhysical432 T R a=actualOldAffinePotentialPhysical432 T' R a:=by
    rcases a with ⟨h,a⟩
    rcases a with p|b
    · rfl
    · rcases b with ⟨b,c⟩
      unfold actualOldAffinePotentialPhysical432 ActualOldOrdinarySharedReferenceTable432.physicalDQReads
        ActualOldOrdinarySharedReferenceTable432.referenceDQReads
      rw [hD b c rfl]
  by_cases hq:q.1∈actualOldAffinePotentialPhysical432 T R a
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
        have hdf:=actualOldPhysicalDFReadEq432 U U' (Us h) (Us' h) cutF h f c q hqread hface
        simpa [actualOldAllChannelRawLTotal432,hi,actualOldAllChannelPhysicalDF432] using
          congrArg (fun t:ℝ=>Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*t)) hdf
      · unfold actualOldAllChannelRawLTotal432
        simp only [hi,if_false]
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu:actualOldSameLevelPossible432 R f.1 u.1.1
        · by_cases hqu:q.1∈(actualOldRegisteredFaceReads432 u.1).image (actualOldOrdinarySignedNativeStored432 cutF h)
          · have hreads:∀e∈actualOldSameLevelEntryReads432 R f.1 u.1.1∪actualOldRegisteredFaceReads432 u.1,
                Us h e=Us' h e:=by
              intro e he
              apply actualOldCopiedSignedReadEq432 h e
              apply hcopy
              unfold actualOldAffineLRead432
              simp only [hq,if_true,hi,if_false]
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨u.1,by simp [hu,hqu],Finset.mem_image.mpr ⟨e,he,rfl⟩⟩)
            have he:=actualOldSameLevelEntryReadEq432
              (restrictActualRealMomentum (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot))
              (Us h) (Us' h) R f.1 u.1.1 f.2 u.1.2 c u.2
              (fun e he=>hreads e (Finset.mem_union_left _ he))
            have hdf:=actualOldPhysicalDFReadEq432 U U' (Us h) (Us' h) cutF h u.1 u.2 q hqread
              (fun e he=>hreads e (Finset.mem_union_right _ (by
                rw [←actualOldSelectedFaceRouteReadsEq432];exact List.mem_toFinset.mpr he)))
            exact congrArg₂ (·*·) he hdf
          · rw [actualOldPhysicalDFOutside432 h u.1 u.2 q hqu,
              actualOldPhysicalDFOutside432 (V:=V') h u.1 u.2 q hqu,mul_zero,mul_zero]
        · have hz:=actualOldSameLevelStructuralZero432
            (restrictActualRealMomentum (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot))
            (Us h) R f.1 u.1.1 f.2 u.1.2 c u.2 hu
          have hz':=actualOldSameLevelStructuralZero432
            (restrictActualRealMomentum (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot))
            (Us' h) R f.1 u.1.1 f.2 u.1.2 c u.2 hu
          change actualCanonicalGaugeCoefficient _ (Us h) R f.1 u.1.1 f.2 u.1.2 c u.2*_=actualCanonicalGaugeCoefficient _ (Us' h) R f.1 u.1.1 f.2 u.1.2 c u.2*_
          rw [hz,hz',zero_mul,zero_mul]
    · rcases b with ⟨b,c⟩
      have hreads:∀e∈actualOldDirectReferenceDQReads432 N (T.bond h b),Us h e=Us' h e:=by
        intro e he
        apply actualOldCopiedSignedReadEq432 h e
        apply hcopy
        simp only [actualOldAffineLRead432,hq,if_true]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
      have hdf:=actualOldPhysicalDQReadEq432 U U' (Us h) (Us' h) cutF h (T.bond h b) c q hqread hreads
      unfold actualOldAllChannelRawLTotal432 ActualOldOrdinarySharedReferenceTable432.physicalDQ
        ActualOldOrdinarySharedReferenceTable432.referenceDQ
      rw [←hD b c rfl,hdf]
  · rw [actualOldActualRawLOutside432 T steps row v cutC R a q hq,
      actualOldActualRawLOutside432 T' steps row v cutC R a q (by simpa [←hpot] using hq)]

end
end Step17Source.Occupied.Marked
