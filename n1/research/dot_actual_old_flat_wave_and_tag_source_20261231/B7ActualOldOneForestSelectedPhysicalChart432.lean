import B7ActualOldSelectedAffineNativeChart432

/-! One actual original native forest determines both the measured
stationary tree germ and the physical selected affine tree mask.
No second arbitrary selected tree supplied to the chronological
client. True original admitted forest and its rooted unique paths
are required, not inferred from the path record alone. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPredictorTrueMean851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- Union of actual rooted native forest path reads. On the true
admitted unique rooted tree paths this is precisely the physical
stored tree edge list. Reverse edges read their stored predecessor. -/
def actualOldOrdinaryForestTreeLinks432 (F:ActualAuxiliaryForestPaths N.val):
    Finset (Link N.val):=
  Finset.univ.biUnion (fun x=>(actualRouteReads (F.root x) (F.route x)).toFinset)

def actualOldOrdinaryForestTreeMask432 (F:ActualAuxiliaryForestPaths N.val)
    (e:Link N.val):Bool:=by
  classical
  exact decide (e∈actualOldOrdinaryForestTreeLinks432 F)

theorem actualOldOrdinaryForestTreeMask_iff432 (F:ActualAuxiliaryForestPaths N.val)
    (e:Link N.val):
    actualOldOrdinaryForestTreeMask432 F e=true↔
      ∃x:Site N.val,e∈actualRouteReads (F.root x) (F.route x):=by
  classical
  simp [actualOldOrdinaryForestTreeMask432,actualOldOrdinaryForestTreeLinks432]

variable {I J Read Seed:Type}[Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)

/-- The exact same physical source forest in the measured old
stationary template now fixes the native active/tree/frozen mask. -/
def actualOldMeasuredPhysicalTree432:Link N.val→Bool:=
  actualOldOrdinaryForestTreeMask432 S.source.measured.template.common.forest

def actualOldWilsonChronologicalOneForestChart432
    (V:Config M.val)
    (T:ActualOldOrdinarySharedReferenceTable432 (I:=I)
      S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
      S.source.measured.template.common.cutF V)
    (v:ActualPhysicalRowScalars)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
    (used:Finset (ActualOldOrdinaryActiveCol432 N M
      S.source.measured.template.common.gaugeStep.L sites r
      (actualOldMeasuredPhysicalTree432 S)))
    (unused:ActualOldOrdinaryActiveCol432 N M
      S.source.measured.template.common.gaugeStep.L sites r
      (actualOldMeasuredPhysicalTree432 S)→ℝ)
    (y:ℝ)(hy:0<y):
    ActualOrdinaryHeldPhysicalCoordinates N
      (ActualOldOrdinaryActiveCol432 N M
        S.source.measured.template.common.gaugeStep.L sites r
        (actualOldMeasuredPhysicalTree432 S))
      (ActualOldAllChannelInputRow432 N M):=
  actualOldWilsonChronologicalSelectedPhysicalChart432 S V T v hnz cut sites r
    (actualOldMeasuredPhysicalTree432 S) UF dchart cfrozen χfrozen used unused y hy

end Step17Source.Occupied.Marked
