import Step05ActualFirstSelectedGasThreeGridGraphReentry432
import ActualLemma11SameLawComponentFactor432

/-! Crucial original Lemma11.1 whole OWN window support for every
actual Used coordinate, including all raw-link colors and every
explicit ratio/score operand. Add the actual physical patch FIRST,
before original augmented gas component formation. Disjoint
components then have the original covariance block factorization
source, not a bare independence assumption. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
open Matrix MeasureTheory
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable {I:Type}[Fintype I][DecidableEq I]
variable (w:Windows I (Link (N*2).val×Fin 3))
variable {FineCell CoarseCell:Type}(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (Bank:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))(n:ℕ)
local notation "Aug"=>actualWickAugmentedBank Bank n
local notation "Key"=>ActualSelectedGasKey Aug
variable (oldRead:ActualSelectedGasKey Bank→ActualOutputDecoratedRead N M)
variable (routeRead:Fin n→ActualOutputDecoratedRead N M)
variable (T:Key→ActualFirstCompleteSupportRecord432 N M (I:=I))
local notation "D"=>actualFirstCompatibleCommonFineExpansion432 N M F L

/-- All true raw active coordinate colors and explicit Gaussian
operands are exactly the same local numerical Used roster. -/
def actualFirstAugmentedGasZRead432(k:Key):Finset I:=
  actualOldComponentCoordinates432 w ((T k).raw D cutF cutN F CF) (T k).explicitZ

def actualFirstAugmentedGasWindowRead432(k:Key):Finset (FSite N):=
  (actualFirstAugmentedGasZRead432 N M L cutF cutN w F CF Bank n T k).biUnion
    (fun i=>(w.patch i).biUnion (fun q=>actualFirstRawEndpointPhysical432 N cutF q.1))

/-- This is the graph read before components, not a modification of
the selected reference after seeing its integrated Gaussian values. -/
def actualFirstAugmentedGasWithWindows432(k:Key):ActualOutputDecoratedRead N M:=
  let B:=actualFirstAugmentedGasDecoratedRead432 N M L cutF cutN w F CF CC
    Bank n oldRead routeRead T k
  {B with fine:={B.fine with windowReads:=B.fine.windowReads∪
    actualFirstAugmentedGasWindowRead432 N M L cutF cutN w F CF Bank n T k}}

def actualFirstNativeUsedSite432(q:Link (N*2).val×Fin 3):FSite N:=
  siteEquiv (N*2) cutF q.1.1

theorem actualFirstAugmentedGasWindowReceipt432(k:Key)(i:I)
    (hi:i∈actualFirstAugmentedGasZRead432 N M L cutF cutN w F CF Bank n T k)
    (q:Link (N*2).val×Fin 3)(hq:q∈w.patch i):
    actualFirstNativeUsedSite432 N cutF q∈
      (actualFirstAugmentedGasWithWindows432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T k).fine.windowReads:=by
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_biUnion.mpr
    ⟨q,hq,by simp [actualFirstNativeUsedSite432,actualFirstRawEndpointPhysical432,
      actualFirstPaperRawLink432,fineLinkSites]⟩⟩

/-- Exact original component type, including all old/mandatory/K
and already selected Wick occurrence labels, with the true own
window geometry attached. -/
abbrev ActualFirstAugmentedGasPhysicalComponent432:=
  ActualPhysicalComponent N M L cutN Aug
    (actualFirstAugmentedGasWithWindows432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstAugmentedGasWindowReceipt432
