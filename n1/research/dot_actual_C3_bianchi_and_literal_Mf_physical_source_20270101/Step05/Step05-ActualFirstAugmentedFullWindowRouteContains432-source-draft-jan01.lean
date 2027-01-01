import Step05ActualFirstWickAugmentedSelectedGraphParity432
import Step05ActualFirstSelectedWickRouteOriginDecorated432
import Step05ActualFirstAugmentedGasOwnWindowRead432

/-! Actual first complete augmented graph inherits all chosen
assignment route support, literally via existing selected gas
decoder, complete three-grid augmentation and added own windows. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948
open scoped BigOperators

theorem actualProjectedSupportOwnWindowEnlarge432 (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
    (D:ActualOutputDecoratedRead N M)(W:Finset (FSite N)):
    projectedDecoratedSupport N M L cutN D⊆projectedDecoratedSupport N M L cutN
      {D with fine:={D.fine with windowReads:=D.fine.windowReads∪W}}:=by
  classical
  intro x hx
  unfold projectedDecoratedSupport at *
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨y,?_,rfl⟩
    simp only [decoratedSupport,Finset.mem_union] at *
    tauto
  · exact Finset.mem_union_right _ h

variable {K0 Out:Type*}[Fintype K0][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K0)(O:PathMatrix K0 Out)(C:PathMatrix K0 K0)
local instance openOccurrenceFinite432 (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance pairOccurrenceFinite432 (i j:Fin n):Fintype (C.Path (key i) (key j)):=
  C.finite (key i) (key j)
variable (d:∀i,ActualWickPhysicalChoice key O C i)
variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (Bank:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
local notation "V"=>ActualSelectedGasKey Bank
local notation "Aug"=>actualWickAugmentedBank Bank n
local notation "Key"=>ActualSelectedGasKey Aug
variable (origin:Fin n→Finset V)
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable {I:Type}[Fintype I][DecidableEq I]
variable (w:Windows I (Link (N*2).val×Fin 3))
variable {FineCell CoarseCell:Type}(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (oldRead:V→ActualOutputDecoratedRead N M)
variable (openRead:∀i,OpenOccurrence key O i→ActualOutputDecoratedRead N M)
variable (pairRead:∀i j,C.Path (key i) (key j)→ActualOutputDecoratedRead N M)
variable (T:Key→ActualFirstCompleteSupportRecord432 N M (I:=I))
local notation "enc"=>(actualSelectedWickAugmentedKeyEquiv432 Bank n).symm
local notation "routeRead"=>actualFirstChosenWickRouteDecorated432 N M key O C d origin oldRead openRead pairRead
local notation "fullRead"=>actualFirstAugmentedGasWithWindows432 N M L cutF cutN w F CF CC
    Bank n oldRead routeRead T

theorem actualFirstAugmentedFullWindowRouteContains432 (v:V⊕Fin n):
    actualWickAugmentedSupport key O C d origin N M L cutN oldRead openRead pairRead v⊆
      projectedDecoratedSupport N M L cutN (fullRead (enc v)):=by
  classical
  let k:=enc v
  have hdecode:actualWickAugmentedDecode Bank n k=v:=
    (actualSelectedWickAugmentedKeyEquiv432 Bank n).apply_symm_apply v
  have hbase:projectedDecoratedSupport N M L cutN
    (actualWickAugmentedRead Bank n oldRead routeRead k)=
      actualWickAugmentedSupport key O C d origin N M L cutN oldRead openRead pairRead v:=by
    unfold actualWickAugmentedRead
    rw [hdecode]
    cases v with
    | inl a=>rfl
    | inr i=>exact actualFirstChosenWickRouteDecoratedSupport432 N M L cutN key O C d origin oldRead openRead pairRead i
  change _⊆projectedDecoratedSupport N M L cutN (fullRead k)
  rw [←hbase]
  have hsub:projectedDecoratedSupport N M L cutN
    (actualWickAugmentedRead Bank n oldRead routeRead k)⊆
    projectedDecoratedSupport N M L cutN
      (actualFirstAugmentedGasDecoratedRead432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T k):=by
    rw [actualFirstAugmentedGasSupport432]
    exact Finset.subset_union_left
  exact hsub.trans (actualProjectedSupportOwnWindowEnlarge432 N M L cutN _ _)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstAugmentedFullWindowRouteContains432
