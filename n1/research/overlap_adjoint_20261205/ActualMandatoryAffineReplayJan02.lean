import ActualExplicitGaugeChartWithCopyQJan02
import ActualOldActualAffineLReadAgreement432
import ActualOldReverseHeldWeightedAffineOwnerValues432

/-! The exact fresh selected L row has its true original geometric
potential, without globally nonzero Qcopy. The same fixed held chart
gives affine-current replay on its actual explicit active endpoints.
Source candidate; original combined native imports not replayed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Key I J Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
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
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)(Qcopy:Config M.val)

/-- Direct fresh L support proof on the actual copied raw L
formula; no use of global Qcopy hnz. -/
theorem actualExplicitRawLQOutsideJan02(a:Row)(q:Col)
    (hq:q.1∉actualOldAffinePotentialPhysical432 T cut a):
    actualExplicitRawLQJan02 P V T v cut Qcopy a q=0:=by
  classical
  rcases a with ⟨h,a⟩
  rcases a with p|b
  · rcases p with ⟨f,i,c⟩
    have hf:∀g∈actualOldOrdinaryReachedFineFaces432 cut f,
        q.1∉(actualOldRegisteredFaceReads432 g).image
          (actualOldOrdinarySignedNativeStored432 C.cutF h):=by
      intro g hg hqg
      obtain ⟨e,he,hq0⟩:=Finset.mem_image.mp hqg
      apply hq
      unfold actualOldAffinePotentialPhysical432 actualOldOrdinaryPhysicalFinePotential432
        actualOldOrdinaryReferenceFinePotential432
      exact Finset.mem_image.mpr ⟨e,Finset.mem_biUnion.mpr
        ⟨g,hg,by simpa [actualOldOrdinaryFacePotential432,actualOldSelectedFaceRouteReadsEq432 g] using he⟩,hq0⟩
    unfold actualExplicitRawLQJan02
    by_cases hi:i=0
    · simp [hi,actualOldPhysicalDFOutside432
        (step:=C.gaugeStep)(cutF:=C.cutF) V h f c q
        (hf f (by simp [actualOldOrdinaryReachedFineFaces432]))]
    · simp only [hi,if_false]
      suffices he:(∑u:F×Fin 3,
          (actualExplicitCopiedInputQJan02 P V v cut Qcopy h).ell (f,c) u*
          actualOldAllChannelPhysicalDF432 (V:=V) (step:=C.gaugeStep) (cutF:=C.cutF) h u.1 u.2 q)=0 by
        rw [he,mul_zero]
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu:u.1∈actualOldOrdinaryReachedFineFaces432 cut f
      · rw [actualOldPhysicalDFOutside432 (step:=C.gaugeStep)(cutF:=C.cutF) V h u.1 u.2 q
          (hf _ hu),mul_zero]
      · have hz:=actualOldOrdinaryEllOutside432 _
          (actualOldOrdinarySignedCopyNative432 C.gaugeStep C.cutF V h) cut f u.1 c u.2 hu
        change (actualCanonicalGaugeCoefficient _ _ cut f.1 u.1.1 f.2 u.1.2 c u.2)*_=_
        rw [hz,zero_mul]
  · rcases b with ⟨b,c⟩
    unfold actualExplicitRawLQJan02
    have he:T.physicalDQ h b c q=0:=T.physicalDQOutside h b c q hq
    simp [he]

variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)

theorem actualExplicitSelectedLQOutsideJan02(a:Row)(q:Col)
    (hq:q.1∉actualOldAffinePotentialPhysical432 T cut a):
    (actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen Qcopy).L a q=0:=by
  unfold actualExplicitSelectedRowsQJan02
  split
  · exact actualExplicitRawLQOutsideJan02 P V T v cut Qcopy a q hq
  · rfl

/-- Exact fixed actual held chart current; only the genuine
possible active columns can depend on standardized coordinates.
The proof compares the original weighted L a+f, not a new row. -/
variable {J0:Type}[Fintype J0][DecidableEq J0]
theorem actualMandatoryAffineCurrentReplayJan02
    (A0:ActualOrdinaryHeldPhysicalCoordinates N J0 Row)
    (z z':A0.used→ℝ)(h:H)(p:InputRow F (RegisteredBond M.val))
    (hzero:∀q:Col,q.1∉actualOldAffinePotentialPhysical432 T cut (h,p)→
      A0.rows.L (h,p) q=0)
    (hheld:∀i:J0,(A0.w.loc i).1∈actualOldAffinePotentialPhysical432 T cut (h,p)→
      actualHeldCompletion A0.used z A0.unused i=
        actualHeldCompletion A0.used z' A0.unused i):
    actualOldReverseHeldWeightedAffineCurrent432 A0 z h p=
      actualOldReverseHeldWeightedAffineCurrent432 A0 z' h p:=by
  classical
  unfold actualOldReverseHeldWeightedAffineCurrent432
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q.1∈actualOldAffinePotentialPhysical432 T cut (h,p)
  · congr 1
    by_cases hi:∃i:J0,A0.w.loc i=q
    · obtain ⟨i,hi⟩:=hi
      rw [←hi,actualHeldCoordinate_at,actualHeldCoordinate_at,hheld i (by simpa [hi] using hq)]
    · simp [actualHeldCoordinate,hi]
  · rw [hzero q hq,zero_mul,zero_mul]


/-- The same physical full row and window map on two principal
Used carriers. Only the selected active completion values are
compared; no off-row numerical coordinates are demanded. -/
theorem actualMandatoryAffineCurrentCrossReplayJan02
    (A0 A1:ActualOrdinaryHeldPhysicalCoordinates N J0 Row)
    (z:A0.used→ℝ)(z':A1.used→ℝ)(h:H)(p:InputRow F (RegisteredBond M.val))
    (hw:A0.w=A1.w)(hr:A0.rows=A1.rows)(hy:A0.y=A1.y)
    (hzero:∀q:Col,q.1∉actualOldAffinePotentialPhysical432 T cut (h,p)→
      A0.rows.L (h,p) q=0)
    (hheld:∀i:J0,(A0.w.loc i).1∈actualOldAffinePotentialPhysical432 T cut (h,p)→
      actualHeldCompletion A0.used z A0.unused i=
        actualHeldCompletion A1.used z' A1.unused i):
    actualOldReverseHeldWeightedAffineCurrent432 A0 z h p=
      actualOldReverseHeldWeightedAffineCurrent432 A1 z' h p:=by
  classical
  unfold actualOldReverseHeldWeightedAffineCurrent432
  rw [←hw,←hr,←hy]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q.1∈actualOldAffinePotentialPhysical432 T cut (h,p)
  · congr 1
    by_cases hi:∃i:J0,A0.w.loc i=q
    · obtain ⟨i,hi⟩:=hi
      rw [←hi,actualHeldCoordinate_at,actualHeldCoordinate_at,hheld i (by simpa [hi] using hq)]
    · simp [actualHeldCoordinate,hi]
  · rw [hzero q hq,zero_mul,zero_mul]

end
end Step17Source.Occupied.Marked
