import B7ActualOldChronologicalOneUsedStage432
import ActualFlagshipBareWilsonTopC3C4Initializer432
import ActualOrdinaryClassicalC3LeadingForce432

/-! Actual original prior C3/C4 on the same chronological OLD raw U. A full H-normalized prior record is evaluated exactly once, with its literal signed transformed paths. Finite selected prefix only. -/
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

local notation "K3" => ActualClassicalC3CoverKey432 N×ActualStationaryHChannel
local notation "K4" => ActualClassicalC4CoverKey432 N×ActualStationaryHChannel

def actualOldChronologicalPriorC3Record432(k:K3):ActualOrdinaryClassicalC3Record N:=
  actualFlagshipBareRectWilsonPrior3_432 S.source.topRow S.source.topMeshes S.source.before k

def actualOldChronologicalPriorC4Record432(k:K4):ActualOrdinaryClassicalC4Record N:=
  actualFlagshipBareRectWilsonPrior4_432 S.source.topRow S.source.topMeshes S.source.before k

def actualOldPriorC3UnitValue432(r:ActualOrdinaryClassicalC3Record N)(U:Paper.GaugeField N):ℂ:=
  ∑ c:Fin 3→Fin 3, ((r.coeff*r.tint c:ℝ):ℂ)*
    ∏ j:Fin 3, actualStationaryBasedValue U r.root (actualClassicalC3Based r j) (c j)

def actualOldPriorC4UnitValue432(r:ActualOrdinaryClassicalC4Record N)(U:Paper.GaugeField N):ℂ:=
  ∑ c:Fin 4→Fin 3, ((r.coeff*r.tint c:ℝ):ℂ)*
    ∏ j:Fin 4, actualStationaryBasedValue U r.root (actualClassicalC4Based r j) (c j)

def actualOldChronologicalPriorC3Value432(k:K3)(z:Used→ℝ):ℂ:=
  actualOldPriorC3UnitValue432 (actualOldChronologicalPriorC3Record432 S k)
    (actualNativeFieldToPaper N C.cutF (A.rawNative z))

def actualOldChronologicalPriorC4Value432(k:K4)(z:Used→ℝ):ℂ:=
  actualOldPriorC4UnitValue432 (actualOldChronologicalPriorC4Record432 S k)
    (actualNativeFieldToPaper N C.cutF (A.rawNative z))

def actualOldChronologicalPriorC3Reads432(k:K3):List (ActualStationaryLink N):=
  actualClassicalC3ReadList (actualOldChronologicalPriorC3Record432 S k)

def actualOldChronologicalPriorC4Reads432(k:K4):List (ActualStationaryLink N):=
  actualClassicalC4ReadList (actualOldChronologicalPriorC4Record432 S k)

/-- The raw/failed-or-long alternative. Original actual good
mask and complete hard product are supplied from the selected
record's complete physical query registry. No division at zero,
no extra H average, and no separate Mayer factor for a color. -/
def actualOldChronologicalPriorC3RawExponent432(β:ℂ)(good:Bool)(hard:ℝ)
    (k:K3)(z:Used→ℝ):ℂ:=
  if good then -β*(hard:ℂ)*actualOldChronologicalPriorC3Value432 S V T v hnz cut
    sites r Sraw Zreads UF dchart cfrozen χfrozen unused y hy k z else 0

def actualOldChronologicalPriorC4RawExponent432(β:ℂ)(good:Bool)(hard:ℝ)
    (k:K4)(z:Used→ℝ):ℂ:=
  if good then -β*(hard:ℂ)*actualOldChronologicalPriorC4Value432 S V T v hnz cut
    sites r Sraw Zreads UF dchart cfrozen χfrozen unused y hy k z else 0

/-- Short remote analytic form: on the actual protected
domain the original good mask is removed. Same raw field,
same exact nonlinear transported curvature record, only
the true analytic outer profile. Taylor split precedes
the one regular Mayer factor. -/
def actualOldChronologicalPriorC3ShortExponent432(β:ℂ)(outer:ℝ)
    (k:K3)(z:Used→ℝ):ℂ:=
  if outer=0 then 0 else -β*(outer:ℂ)*actualOldChronologicalPriorC3Value432 S V T v hnz
    cut sites r Sraw Zreads UF dchart cfrozen χfrozen unused y hy k z

def actualOldChronologicalPriorC4ShortExponent432(β:ℂ)(outer:ℝ)
    (k:K4)(z:Used→ℝ):ℂ:=
  if outer=0 then 0 else -β*(outer:ℂ)*actualOldChronologicalPriorC4Value432 S V T v hnz
    cut sites r Sraw Zreads UF dchart cfrozen χfrozen unused y hy k z

end Step17Source.Occupied.Marked
