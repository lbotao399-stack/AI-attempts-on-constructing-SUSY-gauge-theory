import B7ActualOldWilsonMeasuredC3Chronology432
import ActualOrdinaryBareUniformRowChoice432

/-! Actual same-row old Wilson measured chronology. The physical
unit gauge metric J in I=R−uf J must use the SAME sigma as the
classical input/output row, and actual adjacent rows share sigma,
direct coefficient and positive root bounds. Do not choose a new
measured scalar unit metric independently. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked.VariableHistory
open XuGap.ActualFiniteSU2OverlapU01

/-- All actual previous-output and current-input row parameters
match. This is stronger than sharing accumulated width or
declaring both independently admissible. The positive-root
bounds may be different numerically in another equivalent
representation, but this sufficient native route retains the same
original actual chosen bounds. -/
structure ActualOldAdjacentMeasuredRow432
    (prior next:ActualOrdinaryRowConstants):Prop where
  σ:prior.σout=next.σfine
  cd:prior.cdout=next.cdfine
  root:prior.outRoot=next.fineRoot

/-- Positive list of actual shared consecutive input/output rows.
The final row is separate, so a new step literally appends the
old current row and receives one additional adjacency receipt. -/
def actualOldMeasuredRowChain432:
    List ActualOrdinaryRowConstants→ActualOrdinaryRowConstants→Prop
  | [],_=>True
  | p::ps,r=>ActualOldAdjacentMeasuredRow432 p (ps.headD r) ∧
      actualOldMeasuredRowChain432 ps r

theorem actualOldMeasuredRowChain_append432
    (rs:List ActualOrdinaryRowConstants)(r next:ActualOrdinaryRowConstants)
    (h:actualOldMeasuredRowChain432 rs r)(hn:ActualOldAdjacentMeasuredRow432 r next):
    actualOldMeasuredRowChain432 (rs++[r]) next:=by
  induction rs with
  | nil=>exact ⟨hn,trivial⟩
  | cons p ps ih=>
    rcases h with ⟨hp,ht⟩
    change ActualOldAdjacentMeasuredRow432 p ((ps++[r]).headD next) ∧
      actualOldMeasuredRowChain432 (ps++[r]) next
    refine ⟨?_,ih ht⟩
    cases ps with
    | nil=>exact hp
    | cons a as=>exact hp

theorem actualOldMeasuredRowChain_head432
    (rs:List ActualOrdinaryRowConstants)(r next:ActualOrdinaryRowConstants):
    (rs++[r]).headD next=rs.headD r:=by
  cases rs <;> rfl

structure ActualOldWilsonMeasuredSharedRowState432
    (N M:ℕ+)(Read I:Type)[Fintype I][Nonempty I][DecidableEq I] where
  source:ActualOldWilsonMeasuredState432 N M Read I
  σin_eq:source.measured.σin=source.measured.template.common.row.σfine
  σout_eq:source.measured.σout=source.measured.template.common.row.σout
  topRow_eq:source.topRow=
    (source.before.map ActualFlagshipBareRectStage432.row).headD source.measured.template.common.row
  rowChain:actualOldMeasuredRowChain432 (source.before.map ActualFlagshipBareRectStage432.row)
    source.measured.template.common.row

variable {N M:ℕ+}{Read I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Top Wilson matching uses the very same fine row as the first
ordinary physical comparison. Its top initializer consults only
the fine fields; no fictitious extra hard or intermediate row. -/
def actualOldWilsonTopSharedRowState432
    (topMeshes:ActualFlagshipWilsonTopFamily432)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (forest:ActualAuxiliaryForestPaths N.val)
    (incIn:ActualStationaryAxisIncidence N)(incOut:ActualStationaryAxisIncidence M)
    (lo hi:ℝ)(η K a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read):
    ActualOldWilsonMeasuredSharedRowState432 N M Read I where
  source:=actualOldWilsonTopState432 row topMeshes step hNM row data cutF cutC forest
    incIn incOut row.σfine row.σout lo hi η K a readX readC
  σin_eq:=rfl
  σout_eq:=rfl
  topRow_eq:=rfl
  rowChain:=trivial

namespace ActualOldWilsonMeasuredSharedRowState432
variable {P:ℕ+}{PrevRead PrevI:Type}
  [Fintype PrevI][Nonempty PrevI][DecidableEq PrevI]

def next
    (prev:ActualOldWilsonMeasuredSharedRowState432 P N PrevRead PrevI)
    (meshes:ActualFlagshipBareRectangleMeshFamily432
      prev.source.measured.template.common.gaugeStep)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (row:ActualOrdinaryRowConstants)
    (hrow:ActualOldAdjacentMeasuredRow432 prev.source.measured.template.common.row row)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutC:Paper.Lattice M)(forest:ActualAuxiliaryForestPaths N.val)
    (incOut:ActualStationaryAxisIncidence M)(lo hi:ℝ)(η K a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read):
    ActualOldWilsonMeasuredSharedRowState432 N M Read I where
  source:=prev.source.next meshes step hNM row data cutC forest incOut row.σout
    lo hi η K a readX readC
  σin_eq:=prev.σout_eq.trans hrow.σ
  σout_eq:=rfl
  topRow_eq:=by
    change prev.source.topRow=((prev.source.appendStage meshes).map ActualFlagshipBareRectStage432.row).headD row
    simp only [ActualOldWilsonMeasuredState432.appendStage,List.map_append,List.map_singleton,
      actualOldMeasuredRowChain_head432]
    exact prev.topRow_eq
  rowChain:=by
    change actualOldMeasuredRowChain432
      ((prev.source.appendStage meshes).map ActualFlagshipBareRectStage432.row) row
    simp only [ActualOldWilsonMeasuredState432.appendStage,List.map_append,List.map_singleton]
    exact actualOldMeasuredRowChain_append432 _ _ _ prev.rowChain hrow

end ActualOldWilsonMeasuredSharedRowState432

/-- Actual original before-L old row selection already supplies
the shared input/output row receipt at adjacent smoothing
indices. No new stochastic equality is manufactured. -/
theorem actualOldAdjacentMeasuredRow_fromBareChoices432
    (J K T:ℕ)(κmin σ σ' σ'' γ γ':ℝ)
    (complement complement':ActualRootBounds):
    ActualOldAdjacentMeasuredRow432
      (actualBareAdjacentRowConstants432 J K κmin σ σ' γ complement)
      (actualBareAdjacentRowConstants432 K T κmin σ' σ'' γ' complement'):=by
  rcases actualBareAdjacentRowShared432 J K T κmin σ σ' σ'' γ γ' complement complement'
    with ⟨hσ,hcd,hroot⟩
  exact ⟨hσ,hcd,hroot⟩

end Step17Source.Occupied.Marked
