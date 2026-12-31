import B7ActualOldGaugeOccupiedFlatScalar432
import OriginalActualSelectedCovarianceDerived851

/-! Literal current original old (11.2),(11.4) scalar
functions on the SAME selected chronological row, mask, own
window and copied-field table. No separately chosen covariance,
determinant, center or scalar fit. This is the field-dependent
scalar integrand contribution, NOT an already extracted u_out.
Corrected physical all-H row source required. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPredictorTrueMean851
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read I J Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J]
  [Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

/-- Frozen count is positive physical non-tree LINKS, not
real color coordinates, by the true original generated mask. -/
def actualOldMeasuredFrozenCount432
    (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ):ℕ:=by
  classical
  exact (Finset.univ.filter fun e:Link N.val=>
    actualFrozenLink sites S.source.measured.template.common.gaugeStep.L r
      (actualOldMeasuredPhysicalTree432 S) e=true).card

variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I)
  S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
  S.source.measured.template.common.cutF V)

def actualOldNonflatScalarRows432
    (v:ActualPhysicalRowScalars)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ):
    Rows (ActualOldOrdinaryNativeCol432 N) (ActualOldAllChannelInputRow432 N M):=
  let C:=S.source.measured.template.common
  actualOldOrdinarySelectedRowsOnPhysicalChart432 T C.gaugeHs C.row v C.cutC hnz
    cut sites r (actualOldMeasuredPhysicalTree432 S) UF dchart cfrozen χfrozen

/-- Actual active coordinates; own windows use the same true mask.
The frozen and tree positions remain identity-completed in A. -/
abbrev ActualOldNonflatScalarActive432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ):=
  ActualOldOrdinaryActiveCol432 N M S.source.measured.template.common.gaugeStep.L
    sites r (actualOldMeasuredPhysicalTree432 S)

def actualOldNonflatScalarWindows432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ):=
  actualOldOrdinaryNativeWindows432 N M
    S.source.measured.template.common.gaugeStep.L sites r (actualOldMeasuredPhysicalTree432 S)

def actualOldNonflatScalarPrecision432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (rows:Rows (ActualOldOrdinaryNativeCol432 N) (ActualOldAllChannelInputRow432 N M)):
    Matrix (ActualOldOrdinaryNativeCol432 N) (ActualOldOrdinaryNativeCol432 N) ℝ:=
  fullSelectedGram (actualOldNonflatScalarWindows432 S sites r) rows

def actualOldNonflatScalarActivePrecision432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (rows:Rows (ActualOldOrdinaryNativeCol432 N) (ActualOldAllChannelInputRow432 N M)):
    Matrix (ActualOldNonflatScalarActive432 S sites r)
      (ActualOldNonflatScalarActive432 S sites r) ℝ:=
  fun i j=>actualOldNonflatScalarPrecision432 S sites r rows i.val j.val

def actualOldNonflatScalarCovariance432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (rows:Rows (ActualOldOrdinaryNativeCol432 N) (ActualOldAllChannelInputRow432 N M)):
    Matrix (ActualOldNonflatScalarActive432 S sites r)
      (ActualOldNonflatScalarActive432 S sites r) ℝ:=
  (actualOldNonflatScalarWindows432 S sites r).cov rows

def actualOldNonflatScalarResidualSquare432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (rows:Rows (ActualOldOrdinaryNativeCol432 N) (ActualOldAllChannelInputRow432 N M)):ℝ:=
  let w:=actualOldNonflatScalarWindows432 S sites r
  ∑ k:ActualOldAllChannelInputRow432 N M,
    (rows.f k+∑ i:ActualOldNonflatScalarActive432 S sites r,
      w.coeff rows k (w.loc i)*w.mean rows i)^2

/-- det(I+E) from the actual E=A_active C−I; every
matrix is the same selected full row/own window. In (11.4)
Tr log(I+E) is the true real branch with positive A and C. -/
def actualOldNonflatScalarLogDetResidual432
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (rows:Rows (ActualOldOrdinaryNativeCol432 N) (ActualOldAllChannelInputRow432 N M)):ℝ:=
  Real.log ((actualOldNonflatScalarActivePrecision432 S sites r rows *
    actualOldNonflatScalarCovariance432 S sites r rows).det)

/-- Exact (11.4) plus (11.2) constant-in-Z residual
square. Ahat comes from the same T flat rebuild and same forest.
This is a descriptor of the actual scalar exponent before
rooted chain expansion; it must NOT be retained as a new
global-support Mayer vertex or put directly into W. -/
def actualOldSameChartNonflatGaugeExponent432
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
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (beta:ℂ)(cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ):ℂ:=
  let rows:=actualOldNonflatScalarRows432 S V T v hnz cut sites r UF dchart cfrozen χfrozen
  let A:=actualOldNonflatScalarPrecision432 S sites r rows
  let Ahat:=actualOldMeasuredFlatGram432 S (T.flatTable432 hY) v hnz0 cut r dchart cfrozen χfrozen
  -(actualOldMeasuredFrozenCount432 S sites r:ℂ)*
      Complex.log (actualOldFlatHaarGaussian432 beta)
    - (1/2:ℂ)*((Real.log A.det:ℂ)-(Real.log Ahat.det:ℂ))
    + (1/2:ℂ)*(actualOldNonflatScalarLogDetResidual432 S sites r rows:ℂ)
    - beta/2*(actualOldNonflatScalarResidualSquare432 S sites r rows:ℂ)

end Step17Source.Occupied.Marked
