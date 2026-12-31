import B7ActualOldCrossAffinePotentialGeometry432
import B7ActualOldPhysicalUsedCrossCompletionGeometry432

/-! Actual old varying global completion to one physical Used
Gaussian. The same selected geometry is checked only on each
actual possible row meeting one of the retained own windows.
The full copied protected table record and primitive raw/copy/
held/frozen reads are the original physical sources, never an
arbitrary equality of numerical L/f. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix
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
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)(R:ℕ)
variable (sites:S1→Finset (NativeSite M.val))(sites':S2→Finset (NativeSite M.val))
variable (r:ℝ)(tree tree':Link N.val→Bool)(UF UF':Config N.val)
variable (dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "U"=>actualOldOrdinaryCopiedField432 N step.L V
local notation "U'"=>actualOldOrdinaryCopiedField432 N step.L V'
local notation "Rows0"=>actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T steps row v cutC R
  sites r tree UF dchart cfrozen χfrozen
local notation "Rows1"=>actualOldOrdinarySelectedRowsOnPhysicalChartTotal432 T' steps row v cutC R
  sites' r tree' UF' dchart cfrozen χfrozen
local notation "w1"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "w2"=>actualOldOrdinaryNativeWindows432 N M step.L sites' r tree'
variable (Sraw:Finset (Link N.val))(Zphysical:Finset Col)
variable (hActive:∀q∈actualOldPhysicalUsedOperand432 N Sraw Zphysical,
  actualActiveLink sites step.L r tree q.1=actualActiveLink sites' step.L r tree' q.1)
local notation "J"=> ↥(actualOldPhysicalUsedCommon432 N M step.L r sites tree Sraw Zphysical)
local notation "e1"=>actualOldPhysicalUsedEmbedLeft432 N M step.L r sites tree Sraw Zphysical
local notation "e2"=>actualOldPhysicalUsedEmbedRight432 N M step.L r sites sites' tree tree'
  Sraw Zphysical hActive
variable (hPatch:∀i:J,∀q∈w1.patch (e1 i),
      actualActiveLink sites step.L r tree q.1=actualActiveLink sites' step.L r tree' q.1)
local notation "geo"=>actualOldPhysicalUsedWindowGeometry432 N M step.L r sites sites'
  tree tree' Sraw Zphysical hActive hPatch

/-- Complete physical row reads of an actual possibly incident
column. They are exactly the original primitive field-role packet
and actual fixed copied root record from its protected local
source. hD/hQbarD are derivable from the exact shared bond record
read/unique protected minimizer theorem; not arbitrary fitted
numerical equality. Active/frozen equality follows from actual
10r endpoint seed-presence and tree query closure. -/
structure ActualOldLocalPhysicalAffineRowRead432(a:Row)(q:Col) where
  hD:∀b c,a.2=.inr (b,c)→T.bond a.1 b=T'.bond a.1 b
  hActive:∀e∈actualOldAffinePotentialPhysical432 T R a,
    actualActiveLink sites step.L r tree e=actualActiveLink sites' step.L r tree' e
  hFrozen:∀e∈actualOldAffinePotentialPhysical432 T R a,
    actualFrozenLink sites step.L r tree e=actualFrozenLink sites' step.L r tree' e
  lCopy:∀e∈(actualOldAffineLRead432 T R a q).copied,U e=U' e
  fCopy:∀e∈(actualOldAffineFRead432 T cutC R sites r tree v.tc v.rsel a).copied,U e=U' e
  fHeld:∀e∈(actualOldAffineFRead432 T cutC R sites r tree v.tc v.rsel a).held,V e=V' e
  fUF:∀e∈(actualOldAffineFRead432 T cutC R sites r tree v.tc v.rsel a).frozen,UF e=UF' e
  hQbarD:∀b∈(actualOldAffineFRead432 T cutC R sites r tree v.tc v.rsel a).qbar,
    T.bond actualFirstIdentityChannel432 b=T'.bond actualFirstIdentityChannel432 b
  hQcopy:∀e∈actualOldAffineQbarCopiedReads432 T
    (actualOldAffineFRead432 T cutC R sites r tree v.tc v.rsel a),U e=U' e

variable (receipt:∀i:J,∀q∈w1.patch (e1 i),∀a:Row,
    q.1∈actualOldAffinePotentialPhysical432 T R a→
    ActualOldLocalPhysicalAffineRowRead432 T T' cutC R v sites sites' r tree tree' UF UF' a q)

def actualOldCompleteLocalPhysicalRowAgreement432:
    ActualOldLocalSelectedRowAgreement432 w1 w2 e1 e2 Rows0 Rows1 where
  linear i q hq a:=by
    by_cases hp:q.1∈actualOldAffinePotentialPhysical432 T R a
    · let B:=receipt i q hq a hp
      have he:=actualOldCrossActualSelectedLFieldReadEq432 T T' steps row v cutC R
        sites sites' r tree tree' UF UF' dchart cfrozen χfrozen a q B.hD B.hActive B.lCopy
      simp only [Windows.coeff]
      rw [(geo.active i q hq).eq,he]
    · obtain ⟨h0,h1⟩:=actualOldCrossSelectedLOutsideBoth432 T T' hlift R steps row v cutC
        sites sites' r tree tree' UF UF' dchart cfrozen χfrozen a q hp
      simp [Windows.coeff,h0,h1]
  offset i q hq a hn:=by
    have hp:q.1∈actualOldAffinePotentialPhysical432 T R a:=by
      by_contra hp
      have h0:=actualOldSelectedLOutsidePotential432 T R steps row v cutC sites r tree
        UF dchart cfrozen χfrozen a q hp
      exact hn (by simp [Windows.coeff,h0])
    let B:=receipt i q hq a hp
    exact actualOldCrossActualSelectedFFieldReadEq432 T T' steps row v cutC R
      sites sites' r tree tree' UF UF' dchart cfrozen χfrozen a B.hFrozen B.hD B.hActive
      B.fCopy B.fHeld B.fUF B.hQbarD B.hQcopy

/-- Actual covariance of the one retained physical Used set in
either full completion, identical via the exact physical reindex.
The result is not a new Gaussian fit or all-rows equality. -/
theorem actualOldCompleteLocalPhysicalCovMeanEq432:
    (∀i j:J,w1.cov Rows0 (e1 i) (e1 j)=w2.cov Rows1 (e2 i) (e2 j))∧
    (∀i:J,w1.mean Rows0 (e1 i)=w2.mean Rows1 (e2 i)):=by
  let rr:=actualOldCompleteLocalPhysicalRowAgreement432 T T' hlift steps row v cutC R
    sites sites' r tree tree' UF UF' dchart cfrozen χfrozen Sraw Zphysical hActive hPatch receipt
  exact ⟨fun i j=>actualOldLocalWindowCovEq432 w1 w2 e1 e2 geo Rows0 Rows1 rr i j,
    fun i=>actualOldLocalWindowMeanEq432 w1 w2 e1 e2 geo Rows0 Rows1 rr i⟩

end
end Step17Source.Occupied.Marked
