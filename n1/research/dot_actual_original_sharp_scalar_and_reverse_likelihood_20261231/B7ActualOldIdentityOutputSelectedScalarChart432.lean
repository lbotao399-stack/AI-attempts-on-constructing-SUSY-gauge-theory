import B7ActualOldSameChartNonflatGaugeExponent432
import B7ActualOldFlatFrameAndMeanTheorem432

/-! Original §15.1 identity OUTPUT numerical chart (not the
flat (11.3) reference scalar). Keep true selected seed/frozen
geometry, same forest, physical used subset, held UF and
unused Gaussian assignment. Only actual outer V changes
to identity and the same copied predictor table is rebuilt
on its exact admitted flat frame/nonzero branch. Entire
original coefficient family and tag/guard population still
required for its integrated F_j(1). Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPredictorTrueMean851
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read I J Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J]
  [Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I)
  S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
  S.source.measured.template.common.cutF V)

/-- Actual same-chart selected physical held record that produces
the covariance and mean used by the nonflat descriptor (11.2),
(11.4). Locks forest to the actual measured stage. -/
def actualOldSameForestSelectedHeldScalarChart432
    (v:ActualPhysicalRowScalars)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
    (used:Finset (ActualOldNonflatScalarActive432 S sites r))
    (unused:ActualOldNonflatScalarActive432 S sites r→ℝ)
    (y:ℝ)(hy:0<y):
    ActualOrdinaryHeldPhysicalCoordinates N (ActualOldNonflatScalarActive432 S sites r)
      (ActualOldAllChannelInputRow432 N M):=
  let C:=S.source.measured.template.common
  actualOldOrdinaryNativeHeldChart432 N M C.gaugeStep.L V sites r
    (actualOldMeasuredPhysicalTree432 S)
    (actualOldNonflatScalarRows432 S V T v hnz cut sites r UF dchart cfrozen χfrozen)
    used UF unused y hy C.cutF

/-- Reevaluate the same selected geometric chart at identity
OUTPUT. This constructor does NOT set UF=1, sites=empty or
Gaussian z=0. In particular the true raw fine field of the new
reference is generated from the actual new selected mean and
same physical used completion, not evaluated at identity.
Actual fixed-branch/role read equality at the identity of the
coefficient family must be supplied for these same labels. -/
def actualOldSameForestIdentityOutputHeldScalarChart432
    (hY:∀h:ActualFirstSignedChannel432,∀y:Site M.val,
      actualFrameY
        (actualOldOrdinarySignedCopyNative432 S.source.measured.template.common.gaugeStep
          S.source.measured.template.common.cutF (fun _=>1) h)
        (actualOrderedFrameTable
          (fineCenter S.source.measured.template.common.gaugeStep.L
            S.source.measured.template.common.gaugeStep.hL
            S.source.measured.template.common.hNM y)
          (T.flatSites432 h).lift ((T.flatSites432 h).order y)) 0
          ((T.flatSites432 h).z y)=0)
    (hnz0:∀b:Link M.val,actualAvg ((T.flatTable432 hY).connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (v:ActualPhysicalRowScalars)
    (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
    (used:Finset (ActualOldNonflatScalarActive432 S sites r))
    (unused:ActualOldNonflatScalarActive432 S sites r→ℝ)
    (y:ℝ)(hy:0<y):
    ActualOrdinaryHeldPhysicalCoordinates N (ActualOldNonflatScalarActive432 S sites r)
      (ActualOldAllChannelInputRow432 N M):=
  actualOldSameForestSelectedHeldScalarChart432 S (fun _=>1) (T.flatTable432 hY)
    v hnz0 cut sites r UF dchart cfrozen χfrozen used unused y hy

end Step17Source.Occupied.Marked
