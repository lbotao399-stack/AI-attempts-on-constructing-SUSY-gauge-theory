import Step05ActualSelectedWickAugmentedLocalOpenParity432
import Step05ActualSelectedWickAssignmentScalarFactor432
import ActualLemma11UsedComponentGaussian432

/-! Exact chosen assignment graph embeds into the actual selected
augmented gas graph after all literal first read augmentations.
Only support inclusion needed; original actual key equivalence
preserves every old and route occurrence. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualWickOrderedRecords851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualWickGeneratedBase851 XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948
open XuGap.ActualGeneratedSeedGeometry851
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
variable (origin:Fin n→Finset V)(originKey:Fin n→V)
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (D:V→ActualOutputDecoratedRead N M)
variable (openRead:∀i,OpenOccurrence key O i→ActualOutputDecoratedRead N M)
variable (pairRead:∀i j,C.Path (key i) (key j)→ActualOutputDecoratedRead N M)
variable (fullRead:Key→ActualOutputDecoratedRead N M)
local notation "enc"=>(actualSelectedWickAugmentedKeyEquiv432 Bank n).symm
local notation "G"=>actualWickAugmentedGraph key O C d origin N M L cutN D openRead pairRead
local notation "Full"=>actualProjectedDecoratedComponents N M L cutN fullRead

def actualWickAugmentedGraphToSelected432
    (hreads:∀v,actualWickAugmentedSupport key O C d origin N M L cutN D openRead pairRead v⊆
      projectedDecoratedSupport N M L cutN (fullRead (enc v))):G →g Full where
  toFun:=enc
  map_rel':=by
    intro v w h
    obtain ⟨hne,hnd⟩:=h
    refine ⟨fun he=>hne (enc.injective he),?_⟩
    intro hd
    apply hnd
    rw [Finset.disjoint_left] at *
    intro x hx hy
    exact hd (hreads v hx) (hreads w hy)

theorem actualWickAugmentedSelectedComponentReach432
    (hreads:∀v,actualWickAugmentedSupport key O C d origin N M L cutN D openRead pairRead v⊆
      projectedDecoratedSupport N M L cutN (fullRead (enc v)))
    (v w:V⊕Fin n)(h:G.Reachable v w):
    actualPhysicalComponentOf N M L cutN Aug fullRead (enc v)=
      actualPhysicalComponentOf N M L cutN Aug fullRead (enc w):=
  (actualPhysicalComponentOf_exact N M L cutN Aug fullRead _ _).mpr
    (h.map (actualWickAugmentedGraphToSelected432 key O C d Bank origin N M L cutN D
      openRead pairRead fullRead hreads))

theorem actualFirstSelectedWickOpenComponentParity432
    (hreads:∀v,actualWickAugmentedSupport key O C d origin N M L cutN D openRead pairRead v⊆
      projectedDecoratedSupport N M L cutN (fullRead (enc v)))
    (horigin:∀i,originKey i∈origin i)
    (hsite:∀i,(projectedDecoratedSupport N M L cutN (D (originKey i))).Nonempty)
    (t:WickRecord (Fin n))(ht:t∈actualWickRecords (List.finRange n))(hm:generatedMatch t d)
    (Γ:ActualPhysicalComponent N M L cutN Aug fullRead):
    let sourceComponent:=fun i=>actualPhysicalComponentOf N M L cutN Aug fullRead (enc (.inl (originKey i)))
    (t.opens.filter (fun i=>sourceComponent i=Γ)).length%2=
      ((List.finRange n).filter (fun i=>sourceComponent i=Γ)).length%2:=by
  classical
  intro sourceComponent
  exact actualSelectedWickAugmentedLocalOpenParity432 key O C d origin originKey N M L cutN D
    openRead pairRead (fun v=>actualPhysicalComponentOf N M L cutN Aug fullRead (enc v)) Γ
    horigin hsite (actualWickAugmentedSelectedComponentReach432 key O C d Bank origin N M L cutN D
      openRead pairRead fullRead hreads) t ht hm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstSelectedWickOpenComponentParity432
