import B7ActualOldChronologicalOneUsedStage432
import ActualOldEmittedPriorRoleBank432

/-! Actual chronological old prior evaluation on the SAME
current one-used raw fine gauge field. The previous complete
emission family already contains the original outer-integrated
regular/forced output after all reset and full final remerge.
This is direct evaluation of that previous physical output map,
not a new numerical prior fitted on current z. Source only. -/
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
variable {Q E K Optional Mark PriorRead:Type}
  [DecidableEq E][DecidableEq K][Fintype Mark][LinearOrder Mark]
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (P:Config N.val→ActualOldEmittedPhysicalRoleSource432 (N:=N)
  (Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))
variable (mult:E→ℕ)(optional:Config N.val→Optional→ℂ)

/-- Previous genuine emitted E/K banks at the CURRENT actual
raw U(z), never at copied Ubar, clipped X or repaired Vstar.
The current original labelled raw/old path law reads this
same polynomial once. Optional prior scalar uses same U. -/
def actualOldChronologicalOneUsedPrior432(z:Used→ℝ):
    ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)
      (mult:=mult):=
  actualOldEmittedNextPriorBank432 (P (A.rawNative z)) mult (optional (A.rawNative z))

/-- True prior E/K complete read registry at the same actual
raw argument. The selected original label shapes are common
under physical held completion, not selected by coefficient
nonzero. All prior flags become actual current predicates. -/
def actualOldChronologicalOneUsedPriorReads432(z:Used→ℝ)(e:E⊕K)(J0:Finset Mark):List PriorRead:=
  actualOldEmittedRoleReads432 (P (A.rawNative z)) e J0

end Step17Source.Occupied.Marked
