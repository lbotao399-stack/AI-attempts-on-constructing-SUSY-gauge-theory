import B7ActualOldChronologicalOneUsedStage432
import B7ActualOldGaugeOccupiedFlatScalar432
import ActualFirstWindowDeterminantNumericalRole432
import ActualOldReverseHeldWeightedAffineOwnerValues432

/-! Original OLD optional determinant source. Same actual selected
global Gram, literal same-tag EMPTY-seed flat Gram and same
physical midpoint window roster. A true localPair outside
H200 is a short analytic grouped exponent with one outer
protector; long ordered raw/flat and covariance tails remain
optional even near B. No extra beta or colour Mayer, no
replacement by independently initialized determinant. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualRepairReferenceCell851
open scoped BigOperators
variable {N M:ℕ+}{Read J I Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C" => S.source.measured.template.common
local notation "Tree" => actualOldMeasuredPhysicalTree432 S
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
  (fun _=>(1:ℝ)/(C.gaugeStep.L:ℝ)^(4*C.gaugeStep.J))≠0)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "w0" => actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)


variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Used" => actualOldChronologicalComponentUsed432 S sites r Sraw Zreads
local notation "A" => actualOldChronologicalOneUsedChart432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualPhysicalWindowResidual851 XuGap.NativeSchwartz
open scoped Matrix

variable (hY:∀h:ActualFirstSignedChannel432,∀z:Site M.val,
    actualFrameY
      (actualOldOrdinarySignedCopyNative432 C.gaugeStep C.cutF (fun _=>1) h)
      (actualOrderedFrameTable (fineCenter C.gaugeStep.L C.gaugeStep.hL C.hNM z)
        (T.flatSites432 h).lift ((T.flatSites432 h).order z)) 0
        ((T.flatSites432 h).z z)=0)
variable (hnz0:∀b:Link M.val,actualAvg ((T.flatTable432 hY).connector actualFirstIdentityChannel432 b)
  (fun _=>(1:ℝ)/(C.gaugeStep.L:ℝ)^(4*C.gaugeStep.J))≠0)
local notation "Gram" => fullSelectedGram A.w A.rows
local notation "Flat" => actualOldMeasuredFlatGram432 S (T.flatTable432 hY) v hnz0 cut r dchart cfrozen χfrozen
local notation "Win" => actualOldReversePhysicalAllWindows432 (N:=N) C.gaugeStep.L r
local notation "Label" => ActualFirstPhysicalDeterminantLabel432 (Link N.val)

/-- Same exact physical pair coefficient as mandatory B, except
shortness/near exclusion is not a numerical choice. True physical
two endpoints of the block are the original H200 anchor. -/
def actualOldOptionalDetEligible432:Label→Prop
  | .localPair e=>¬∃s:Seed,originalFullMandatoryNear851 sites r
      (fun _:Link N.val=>OriginalShortMandatoryKind851.pairedWindowLog)
      (actualOldDetPhysicalAnchors432 (m:=M.val) C.gaugeStep.L) e s
  | _=>True

def actualOldChronologicalDetNegativeLog432(p:Label):ℝ:=
  actualFirstPhysicalDeterminantNegativeLog432 Gram Flat Win Win p

theorem actualOldChronologicalDetLocalPair432(e:Link N.val):
    actualOldChronologicalDetNegativeLog432 S V T v hnz cut sites r Sraw Zreads
      UF dchart cfrozen χfrozen unused y hy hY hnz0 (.localPair e)=
      ∑c:Fin 3,actualFirstWindowPairedLocalLog432 Gram Flat Win Win (e,c):=rfl

/-- One actual selected short local determinant exponent with
outer profile BEFORE grade Taylor/Mayer; zero-safe off domain.
Long exact signed ordered tails have no extra protector here,
and use their own fixed physical label/complete path read.
One colour block is never split into three Mayer factors. -/
def actualOldChronologicalDetOptionalExponent432
    (outer:(Used→ℝ)→Link N.val→ℝ)(z:Used→ℝ)(p:{p:Label//actualOldOptionalDetEligible432 S sites r p}):ℂ:=
  let F:=actualOldChronologicalDetNegativeLog432 S V T v hnz cut sites r Sraw Zreads
    UF dchart cfrozen χfrozen unused y hy hY hnz0 p.val
  match p.val with
  | .localPair e=>if outer z e=0 then 0 else -(outer z e:ℂ)*(F:ℂ)
  | _=>-(F:ℂ)

/-- Full physical path read labels retained (actual numerical
window-row and tag/selector/test closure attached separately).
True actual local/long determinant cap from original resolvent
source and original fixed derivative sequence remain required. -/
def actualOldChronologicalDetReadLabels432(p:Label):List (Link N.val×Fin 3):=
  actualFirstPhysicalDeterminantReads432 p

end Step17Source.Occupied.Marked
