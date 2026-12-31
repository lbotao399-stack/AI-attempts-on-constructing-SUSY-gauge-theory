import ActualOldActualAffineFReadAgreement432
import B7ActualOldPhysicalUsedCrossCompletionGeometry432

/-! Actual old copied Total f row and selected L/f numerical
agreement on the exact primitive physical dependency packet.
Only the actual local possible-row seed/frozen/active mask
must agree across two global completions; actual UF*Ubar^-1
compact log, same protected local table record reentry. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  ActualGeneratedAffineMask851 ActualGeneratedSeedGeometry851 NativeSchwartz
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I Seed1 Seed2:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed1][Fintype Seed2]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Row" => ActualOldAllChannelInputRow432 N M
local notation "Col" => ActualOldFineCol432 N.val
local notation "AP" => ActualOldAffineReadPacket432 N M
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V V':Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
  (T':ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V')
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)(R:ℕ)
variable (sites:Seed1→Finset (NativeSite M.val))(sites':Seed2→Finset (NativeSite M.val))(r:ℝ)
  (tree tree':Link N.val→Bool)
  (UF UF':Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "U" => actualOldOrdinaryCopiedField432 N step.L V
local notation "U'" => actualOldOrdinaryCopiedField432 N step.L V'
local notation "fV" => actualOldOrdinaryFrozenVec432 N M step.L sites r tree
  (actualOldRawFrozenLogVec432 U UF dchart cfrozen v.t χfrozen)
local notation "fV'" => actualOldOrdinaryFrozenVec432 N M step.L sites' r tree'
  (actualOldRawFrozenLogVec432 U' UF' dchart cfrozen v.t χfrozen)
local notation "Rows0" => actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T steps row v cutC R sites r tree UF dchart cfrozen χfrozen
local notation "Rows1" => actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T' steps row v cutC R sites' r tree' UF' dchart cfrozen χfrozen

theorem actualOldCrossFrozenLogPhysicalReadEq432(q:Col)(hU:U q.1=U' q.1)(hUF:UF q.1=UF' q.1)
    (hFrozen:actualFrozenLink sites step.L r tree q.1=actualFrozenLink sites' step.L r tree' q.1):
    fV q=fV' q:=by
  unfold actualOldOrdinaryFrozenVec432 actualOldRawFrozenLogVec432
  rw [hU,hUF,hFrozen]

theorem actualOldCrossAffinePotentialEq432(a:Row)
    (hD:∀b c,a.2=.inr (b,c)→T.bond a.1 b=T'.bond a.1 b):
    actualOldAffinePotentialPhysical432 T R a=actualOldAffinePotentialPhysical432 T' R a:=by
  rcases a with ⟨h,a⟩
  rcases a with p|b
  · rfl
  · rcases b with ⟨b,c⟩
    unfold actualOldAffinePotentialPhysical432 ActualOldOrdinarySharedReferenceTable432.physicalDQReads
      ActualOldOrdinarySharedReferenceTable432.referenceDQReads
    rw [hD b c rfl]

theorem actualOldCrossAffineRowSelectionEq432(a:Row)
    (hD:∀b c,a.2=.inr (b,c)→T.bond a.1 b=T'.bond a.1 b)
    (hA:∀e∈actualOldAffinePotentialPhysical432 T R a,
      actualActiveLink sites step.L r tree e=actualActiveLink sites' step.L r tree' e):
    actualOldAffineRowSelected432 T R sites r tree a=
      actualOldAffineRowSelected432 T' R sites' r tree' a:=by
  rcases a with ⟨h,a⟩
  rcases a with p|b
  · exact actualOldCrossCompletionSelectedRowEq432 N M step.L r sites sites' tree tree'
      _ _ p.1 rfl hA
  · rcases b with ⟨b,c⟩
    unfold actualOldAffineRowSelected432 actualOldOrdinarySelectNoise432
    exact actualOldCrossCompletionSelectedRowEq432 N M step.L r sites sites' tree tree'
      _ _ b (actualOldCrossAffinePotentialEq432 T T' R (h,.inr (b,c)) hD) hA

theorem actualOldCrossActualSelectedLFieldReadEq432(a:Row)(q:Col)
    (hD:∀b c,a.2=.inr (b,c)→T.bond a.1 b=T'.bond a.1 b)
    (hA:∀e∈actualOldAffinePotentialPhysical432 T R a,
      actualActiveLink sites step.L r tree e=actualActiveLink sites' step.L r tree' e)
    (hcopy:∀e∈(actualOldAffineLRead432 T R a q).copied,U e=U' e):
    Rows0.L a q=Rows1.L a q:=by
  have hsel:=actualOldCrossAffineRowSelectionEq432 T T' R sites sites' r tree tree' a hD hA
  have he:=actualOldActualRawLFieldReadEq432 T T' steps row v cutC R a q hD hcopy
  change (if actualOldAffineRowSelected432 T R sites r tree a then
    actualOldAllChannelRawLTotal432 T steps row v V cutC R a q else 0)=
    (if actualOldAffineRowSelected432 T' R sites' r tree' a then
    actualOldAllChannelRawLTotal432 T' steps row v V' cutC R a q else 0)
  rw [hsel,he]

theorem actualOldCrossActualSelectedFFieldReadEq432(a:Row)
    (hFrozen:∀e∈actualOldAffinePotentialPhysical432 T R a,
      actualFrozenLink sites step.L r tree e=actualFrozenLink sites' step.L r tree' e)
    (hD:∀b c,a.2=.inr (b,c)→T.bond a.1 b=T'.bond a.1 b)
    (hA:∀e∈actualOldAffinePotentialPhysical432 T R a,
      actualActiveLink sites step.L r tree e=actualActiveLink sites' step.L r tree' e)
    (hcopy:∀e∈(actualOldAffineFRead432 T cutC R sites r tree v.tc v.rsel a).copied,U e=U' e)
    (hheld:∀e∈(actualOldAffineFRead432 T cutC R sites r tree v.tc v.rsel a).held,V e=V' e)
    (hUF:∀e∈(actualOldAffineFRead432 T cutC R sites r tree v.tc v.rsel a).frozen,UF e=UF' e)
    (hQbarD:∀b∈(actualOldAffineFRead432 T cutC R sites r tree v.tc v.rsel a).qbar,
      T.bond actualFirstIdentityChannel432 b=T'.bond actualFirstIdentityChannel432 b)
    (hQcopy:∀e∈actualOldAffineQbarCopiedReads432 T
      (actualOldAffineFRead432 T cutC R sites r tree v.tc v.rsel a),U e=U' e):
    Rows0.f a=Rows1.f a:=by
  classical
  have hsel:=actualOldCrossAffineRowSelectionEq432 T T' R sites sites' r tree tree' a hD hA
  let off:=actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R v.tc v.rsel a
  have hoff:=actualOldActualAffineOffsetFieldReadEq432 T T' steps row v cutC R a
    (fun e he=>hcopy e (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,off,he]))
    (fun e he=>hheld e (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,off,he]))
    (fun b hb=>hQbarD b (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,off,hb]))
    (fun e he=>by
      obtain ⟨b,hb,he0⟩:=Finset.mem_biUnion.mp he
      exact hQcopy e (Finset.mem_biUnion.mpr
        ⟨b,by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,off,hb],he0⟩))
  have hpot:=actualOldCrossAffinePotentialEq432 T T' R a hD
  have hsum:(∑q:Col,actualOldAllChannelRawLTotal432 T steps row v V cutC R a q*fV q)=
    ∑q:Col,actualOldAllChannelRawLTotal432 T' steps row v V' cutC R a q*fV' q:=by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hp:q.1∈actualOldAffinePotentialPhysical432 T R a
    · have hfr:=hFrozen q.1 hp
      cases hF0:actualFrozenLink sites step.L r tree q.1
      · simp [actualOldOrdinaryFrozenVec432,hF0,←hfr]
      · have hq:q.1∈actualOldAffineFrozenPotential432 T R sites r tree a:=
          Finset.mem_filter.mpr ⟨hp,by simpa using hF0⟩
        have hU0:=hcopy q.1 (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,hq])
        have hUF0:=hUF q.1 (by simp [actualOldAffineFRead432,actualOldAffinePacketUnion432,hq])
        have hL:=actualOldActualRawLFieldReadEq432 T T' steps row v cutC R a q hD
          (fun e he=>hcopy e (by
            unfold actualOldAffineFRead432 actualOldAffinePacketUnion432 actualOldAffinePacketBiUnion432
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨q,Finset.mem_product.mpr ⟨hq,Finset.mem_univ _⟩,he⟩))))
        rw [hL,actualOldCrossFrozenLogPhysicalReadEq432 (V:=V) (V':=V') (step:=step)
          sites sites' r tree tree' UF UF' dchart cfrozen χfrozen q hU0 hUF0 hfr]
    · rw [actualOldActualRawLOutside432 T steps row v cutC R a q hp,
        actualOldActualRawLOutside432 T' steps row v cutC R a q (by simpa [←hpot] using hp),
        zero_mul,zero_mul]
  change (if actualOldAffineRowSelected432 T R sites r tree a then
    actualOldAllChannelRawOffsetTotal432 T steps row v V cutC R a+
      ∑ q:Col,actualOldAllChannelRawLTotal432 T steps row v V cutC R a q*fV q else 0)=
    (if actualOldAffineRowSelected432 T' R sites r tree a then
    actualOldAllChannelRawOffsetTotal432 T' steps row v V' cutC R a+
      ∑ q:Col,actualOldAllChannelRawLTotal432 T' steps row v V' cutC R a q*fV' q else 0)
  rw [hsel,hoff,hsum]

end
end Step17Source.Occupied.Marked
