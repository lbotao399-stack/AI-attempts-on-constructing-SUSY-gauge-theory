import B7ActualOldCrossCompletionAffineReadAgreement432
import ActualOldCopiedSharedBondRecordReadAgreement432

/-! All-order derivative potential equality depends on the
actual common centered lift geometry, not protected numerical
z or selected frame order at far sites. Thus no arbitrary
remote numerical bond equality is needed to drop structurally
impossible row/column incidences. Only rows meeting true local
window require the genuine protected copied numerical read.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N M:ℕ+}{I S1 S2:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype S1][Fintype S2]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>ActualOldFineCol432 N.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V V':Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (T':ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V')
variable (hlift:∀h:H,(T.sites h).lift=(T'.sites h).lift)

theorem actualOldCrossDQPotentialGeometryEq432(h:H)(b:Link M.val):
    T.physicalDQReads h b=T'.physicalDQReads h b:=by
  unfold ActualOldOrdinarySharedReferenceTable432.physicalDQReads
    ActualOldOrdinarySharedReferenceTable432.referenceDQReads
    actualOldDirectReferenceDQReads432 ActualOldOrdinarySharedReferenceTable432.bond
    actualFirstSharedSiteBondRecord432
  rw [hlift h]

variable (R:ℕ)
theorem actualOldCrossAffinePotentialGeometryEq432(a:Row):
    actualOldAffinePotentialPhysical432 T R a=actualOldAffinePotentialPhysical432 T' R a:=by
  rcases a with ⟨h,a⟩
  rcases a with p|b
  · rfl
  · rcases b with ⟨b,c⟩
    exact actualOldCrossDQPotentialGeometryEq432 T T' hlift h b

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)
variable (sites:S1→Finset (NativeSite M.val))(sites':S2→Finset (NativeSite M.val))
variable (r:ℝ)(tree tree':Link N.val→Bool)(UF UF':Config N.val)
variable (dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Rows0"=>actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T steps row v cutC R
  sites r tree UF dchart cfrozen χfrozen
local notation "Rows1"=>actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T' steps row v cutC R
  sites' r tree' UF' dchart cfrozen χfrozen

theorem actualOldSelectedLOutsidePotential432(a:Row)(q:Col)
    (h:q.1∉actualOldAffinePotentialPhysical432 T R a):
    Rows0.L a q=0:=by
  change (if actualOldAffineRowSelected432 T R sites r tree a then
    actualOldAllChannelRawLTotal432 T steps row v V cutC R a q else 0)=0
  simp [actualOldActualRawLOutside432 T steps row v cutC R a q h]

theorem actualOldCrossSelectedLOutsideBoth432(a:Row)(q:Col)
    (h:q.1∉actualOldAffinePotentialPhysical432 T R a):
    Rows0.L a q=0∧Rows1.L a q=0:=by
  exact ⟨actualOldSelectedLOutsidePotential432 T R steps row v cutC sites r tree UF dchart cfrozen χfrozen a q h,
    actualOldSelectedLOutsidePotential432 T' R steps row v cutC sites' r tree' UF' dchart cfrozen χfrozen a q
      (by simpa [←actualOldCrossAffinePotentialGeometryEq432 T T' hlift R a] using h)⟩

end
end Step17Source.Occupied.Marked
