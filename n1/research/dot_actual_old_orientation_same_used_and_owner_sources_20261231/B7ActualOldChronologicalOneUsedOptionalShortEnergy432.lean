import B7ActualOldChronologicalOneUsedStage432
import ActualOldReverseHeldTaggedGeneratedOwnerNumerics432
import B7ActualOldAnalyticPairedRawEnergy432

/-! One actual original OLD chronology optional short exponent source on same
Used chart as the native occupied branch. Raw predictor geometry
is built from the literal same copied table, true original
tag decode and actual current thresholds, not a free G.
Both generated moving input and owner H1 use exactly that
registered raw tag tuple. Remaining corrected actual energies,
outer reference/complete query guards and estimates separate.
Source only. -/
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

open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualOldReversePhysicalOwnerGeometryValues432
open scoped Matrix
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box0" => (Fin 4→Fin C.gaugeStep.L)
local instance : Nonempty Box0:=⟨fun _=>⟨0,C.gaugeStep.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin C.gaugeStep.J→Box0)→TagB)
variable (δF δQ Cn:ℝ)(hδ:δQ≤1)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
local notation "Moving" => actualOldReverseHeldTaggedMovingInput432 G A a b hδ C.gaugeHs C.gaugeStep
  C.row v V C.cutC cut

variable (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
variable (covered:Site N.val→Bool)

local notation "OG" =>
  actualOldReverseHeldTrueOwnerGeometry432 T C.gaugeHs C.row v C.cutC hnz cut sites r Tree
    anchorsTag covered

variable (j0:ℝ)(β:ℂ)(Aflat:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable (bad:(Used→ℝ)→Site N.val→Bool)(rlink:(Used→ℝ)→Link N.val→ℝ)

/-- SAME A already used in old measured occupied B. One complete
true raw tag tuple gives the current moving physical rows and
H1 likelihood on the exact SAME standardized coordinates.
No independent row values/covariance/mean likelihood. -/
local notation "OV" =>
  actualOldReverseHeldWeightedOwnerValues432 A Moving j0 β Aflat C.gaugeStep.L r
    χ rho δ W cchart Sf Sn covered bad (actualActiveLink sites C.gaugeStep.L r Tree) rlink
    C.gaugeStep.J (fun (_:Unit)=>rawSiteOK432 G)
    (fun (_:Unit)=>rawSiteEligible432 G) (fun (_:Unit)=>rawBondOK432 G)
    decode (fun _=>()) a b


/-- Genuine short analytic Input on the SAME raw held chart and
original stationary row history. Only replace moving tagged
Q by the minimizing-frame/mean analytic germ; all other
actual U/V/Ubar/ell/M/N rows are unchanged. This germ is used
only inside its actual complete protected chart with strict
uniqueness and nonzero denominator, not as a global raw field. -/
def actualOldChronologicalAnalyticShortRows432(z:Used→ℝ)(h:ActualFirstSignedChannel432):=
  (actualOldReverseHeldMovingInput432 A C.gaugeHs C.gaugeStep C.row v V C.cutC
    (fun z e=>actualOldAnalyticMinQ432 G (A.rawNative z) e) cut z h).eval

local notation "Dg" => actualOldChronologicalAnalyticShortRows432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy axialDecode member decode δF δQ Cn

/-- Outside GLOBAL H200, not simply outside a selected Γ's
owner count. This exact physical parent roster is selected
by the original complete graph and protected short-label
eligibility; numerical values do not choose labels. -/
local notation "Rraw" => actualOldAnalyticOptionalRawRoster432 sites r (OG).fine (OG).noise
  (OG).coarse (OG).compl
local notation "Rmean" => actualOldAnalyticOptionalMeanRoster432 (OG).selected sites r
  (OG).fine (OG).noise

/-- Zero-safe profile branch: if the actual outer protector is zero,
the exponent is zero without invoking the analytic-germ evaluator. -/
def actualOldChronologicalShortRawExponent432
    (outer:(Used→ℝ)→Rraw→ℝ)(z:Used→ℝ)(p:Rraw):ℂ:=
  if outer z p=0 then 0 else
  actualOldShortAnalyticGroupedExponent432 (Dg z) (OG).w (OG).selected ((OV).cur z)
    β (outer z p) p.val.1 p.val.2

def actualOldChronologicalShortMeanExponent432
    (outer:(Used→ℝ)→Rmean→ℝ)(z:Used→ℝ)(p:Rmean):ℂ:=
  if outer z p=0 then 0 else
  actualOldShortAnalyticMeanExponent432 (OG).selected ((OV).mean z)
    β (outer z p) p.val.1 p.val.2

/-- These are the actual short exponents before the original
Taylor grade decomposition and single Mayer construction.
The actual outer profile (covering true axial V-link and
rotated a arguments), complete read and protected-chart
receipt and Taylor prices remain original source. No term
is evaluated from a Borel clipped selector off its intact
domain merely because a scalar coefficient happens to vanish. -/

end Step17Source.Occupied.Marked
