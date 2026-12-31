import Step05ActualFirstRepairReadCallbacks432
import ActualChronologicalProjectedSupport432
import ActualFirstCommonCoverRead432
import ActualFirstSelectedHeldWickSource432
import ActualFirstTreeRootCaseFromCompound432

/-! Concrete original numerical X raw-MID callback subset and lifted
hard-fine source read union on the actual chosen physical law.
All higher choosing/fit/negative/window/score guards must be adjoined
from their original records; this subset is not the complete callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.Sprint19 XuGap.ActualRepairReferenceCell851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstXPaperMidReadList432 (F:ActualAuxiliaryForestPaths N.val)
    (cutF:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):List (CoarseLink N):=
  (actualFirstXMidReads432 F ((siteEquiv N cutF).symm e.1,e.2)).map
    (fun l=>(siteEquiv N cutF l.1,l.2))

def actualFirstXPaperHardReadSet432 (F:ActualAuxiliaryForestPaths N.val)
    (cutF:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):Finset (FineLink N):=
  ((actualFirstXPaperMidReadList432 F cutF e).map
    (fun l=>({firstLink N l,secondLink N l}:Finset (FineLink N)))).foldr (·∪·) ∅

theorem actualFirstXHardReadMem432 (F:ActualAuxiliaryForestPaths N.val)
    (cutF:Paper.Lattice N)(e:Paper.Lattice N×Fin 4)(l:CoarseLink N)
    (hl:l∈actualFirstXPaperMidReadList432 F cutF e):
    firstLink N l∈actualFirstXPaperHardReadSet432 F cutF e ∧
      secondLink N l∈actualFirstXPaperHardReadSet432 F cutF e:=by
  unfold actualFirstXPaperHardReadSet432
  generalize actualFirstXPaperMidReadList432 F cutF e=q at hl ⊢
  induction q with
  | nil=>simp at hl
  | cons r q ih=>
    simp only [List.mem_cons] at hl
    rcases hl with rfl|hl
    · simp
    · have h:=ih hl
      exact ⟨Finset.mem_union_right _ h.1,Finset.mem_union_right _ h.2⟩

/-- Original numerical MID raw link and its two complete physical
hard halves; no independent hard-half stochastic draw. -/
theorem actualFirstRawMIDLocal432 (U V:Paper.GaugeField (N*2))
    (l:CoarseLink N)
    (h1:U (firstLink N l)=V (firstLink N l))
    (h2:U (secondLink N l)=V (secondLink N l)):
    Paper.fermionLinks U l=Paper.fermionLinks V l:=by
  exact congrArg₂ (·*·) h1 h2

variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]
/-- Same used-coordinate chart: any original full-bank completion
outside actual U gives the same numerical raw hard-fine link once
all of that link's actual active colors occur in U. -/
theorem actualFirstRawFineUsed432 (A:ActualFirstHeldPhysicalCoordinates N I R)
    (z:A.used→ℝ)(u v:I→ℝ)(l:FineLink N)
    (h:∀i:I,(A.w.loc i).1=((siteEquiv (N*2) A.cut).symm l.1,l.2)→i∈A.used):
    ({A with unused:=u}:ActualFirstHeldPhysicalCoordinates N I R).rawFine z l =
      ({A with unused:=v}:ActualFirstHeldPhysicalCoordinates N I R).rawFine z l:=by
  unfold ActualFirstHeldPhysicalCoordinates.rawFine actualNativeFieldToPaper
    ActualFirstHeldPhysicalCoordinates.rawNative
  congr 1
  exact actualHeldNativeField_used A.w A.rows (Real.sqrt A.y)⁻¹ A.Ubar A.UF
    A.frozen A.used z u v _ h

/-- Pure numerical raw callback subset as actual projected MID
geometry. It retains physical hard halves via actual hardReadSites;
it deliberately makes NO claim to supply guard/fit/score reads. -/
def actualFirstXRawReadSubset432 (F:ActualAuxiliaryForestPaths N.val)
    (cutF:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):ActualOutputDecoratedRead N M where
  fine:=⟨∅,[],actualFirstXPaperMidReadList432 F cutF e,[],[],∅,∅,∅,∅,∅,∅,∅⟩
  output:=∅

#print axioms actualFirstXHardReadMem432
#print axioms actualFirstRawMIDLocal432
#print axioms actualFirstRawFineUsed432
end Step17Source.Occupied.Marked

/-! Second literal subset: complete Author stationary/tree/predictor
read sets for each actual numerical hard-fine X read. The map bondOf
must be the already selected actual reference crossing map. This
is the physical derivative/window geometry addition, not a new
numerical dependency or invented selection. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.Sprint19 XuGap.ActualRepairReferenceCell851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
  (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)
  (tree:ActualStationaryPaperTree (N*2))
  (bondOf:FineLink N→Option (Paper.Lattice M×Fin 4))
  (F:ActualAuxiliaryForestPaths N.val)

def actualFirstXCommonPhysicalReadSet432 (e:Paper.Lattice N×Fin 4):
    Finset (FineLink N):=
  (actualFirstXPaperHardReadSet432 F cutN e).biUnion
    (fun l=>actualFirstCommonTreeQ1ReadSet432 step hNM cutN cutOut Ucopy T tree l (bondOf l))

theorem actualFirstXCommonPhysicalReadMem432 (e:Paper.Lattice N×Fin 4)
    (l q:FineLink N)
    (hl:l∈actualFirstXPaperHardReadSet432 F cutN e)
    (hq:q∈actualFirstCommonTreeQ1ReadSet432 step hNM cutN cutOut Ucopy T tree l (bondOf l)):
    q∈actualFirstXCommonPhysicalReadSet432 step hNM cutN cutOut Ucopy T tree bondOf F e:=by
  classical
  exact Finset.mem_biUnion.mpr ⟨l,hl,hq⟩

def actualFirstXCommonReadSubset432 (e:Paper.Lattice N×Fin 4):ActualOutputDecoratedRead N M:=
  let D:=actualFirstXRawReadSubset432 (M:=M) F cutN e
  { D with fine:={D.fine with finePaths:=
      ((actualFirstXCommonPhysicalReadSet432 step hNM cutN cutOut Ucopy T tree bondOf F e).toList.map
        (fun l=>[l])) } }

#print axioms actualFirstXCommonPhysicalReadMem432
end Step17Source.Occupied.Marked

/-! Append in the same file after adding import
ActualFirstTreeRootCaseFromCompound432 (actual crossing source). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.Sprint19 XuGap.ActualRepairReferenceCell851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
  (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)
  (tree:ActualStationaryPaperTree (N*2))(F:ActualAuxiliaryForestPaths N.val)

/-- No arbitrary bondOf remains: original positive hard-parity/MID
crossing map, including possible modular alias. -/
def actualFirstXRegisteredCommonReadSubset432 (e:Paper.Lattice N×Fin 4):
    ActualOutputDecoratedRead N M:=
  actualFirstXCommonReadSubset432 step hNM cutN cutOut Ucopy T tree
    (actualFirstCrossingBond432 N M step.L cutN) F e

theorem actualFirstXRegisteredCommonPrefix432
    (hRoots:ActualFirstHardTreeParentReceipt432 (M:=M) step.L cutN tree)
    (e:Paper.Lattice N×Fin 4)(q:FineLink N)
    (hq:q∈actualFirstXCommonPhysicalReadSet432 step hNM cutN cutOut Ucopy T tree
      (actualFirstCrossingBond432 N M step.L cutN) F e):
    ∃l∈actualFirstXPaperHardReadSet432 F cutN e,∃p:List Step,
      p.length≤actualFirstCommonTreeQ1PrefixCap432 step hNM cutN cutOut Ucopy T tree l
        (actualFirstCrossingBond432 N M step.L cutN l) ∧
      actualOccupiedPaperRouteEnd (tree.root l.1) p=q.1:=by
  classical
  unfold actualFirstXCommonPhysicalReadSet432 at hq
  obtain ⟨l,hl,hq⟩:=Finset.mem_biUnion.mp hq
  have hr:=actualFirstTreeRootCaseOfCompound432 step hNM cutN tree hRoots l
  have hAlign:=actualFirstTreeEdgeRootCase_aligned432 step cutN tree l
     (actualFirstCrossingBond432 N M step.L cutN l) hr
  obtain ⟨p,hp,hh⟩:=actualFirstCommonTreeQ1ReadPrefix432 step hNM cutN cutOut Ucopy
    T tree l (actualFirstCrossingBond432 N M step.L cutN l) hAlign q hq
  exact ⟨l,hl,p,hp,hh⟩

#print axioms actualFirstXRegisteredCommonPrefix432
end Step17Source.Occupied.Marked