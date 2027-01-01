import Step05ActualFirstAugmentedGasOwnWindowRead432

/-! Exact actual original Γ-local Used fiber equals union of every
true member's numerical raw/explicit Z coordinates. This ties the
same local full first reconstruction to Lemma11 original graph
fiber, rather than using a separate T-only graph or raw-only
conditional covariance. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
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
local notation "E"=>actualFirstCompatibleCommonFineExpansion432 N M F L
local notation "D"=>actualFirstAugmentedGasWithWindows432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T
local notation "zread"=>actualFirstAugmentedGasZRead432 N M L cutF cutN w F CF Bank n T
local notation "Used"=>actualSelectedUsedCoordinates zread
local notation "Comp"=>ActualPhysicalComponent N M L cutN Aug D
local notation "p"=>actualPhysicalUsedComponent N M L cutN Aug D zread

def actualFirstAugmentedGasLocalUsed432(c:Comp):Finset I:=
  c.1.biUnion zread

def actualFirstAugmentedGasLocalRaw432(c:Comp):Finset (Link (N*2).val):=
  c.1.biUnion (fun k=>(T k).raw E cutF cutN F CF)

def actualFirstAugmentedGasLocalExplicitZ432(c:Comp):Finset I:=
  c.1.biUnion (fun k=>(T k).explicitZ)

theorem actualFirstAugmentedGasLocalUsedUnion432(c:Comp):
    actualFirstAugmentedGasLocalUsed432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T c=
    actualOldComponentCoordinates432 w
      (actualFirstAugmentedGasLocalRaw432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T c)
      (actualFirstAugmentedGasLocalExplicitZ432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T c):=by
  classical
  ext i
  simp [actualFirstAugmentedGasLocalUsed432,actualFirstAugmentedGasLocalRaw432,
    actualFirstAugmentedGasLocalExplicitZ432,actualFirstAugmentedGasZRead432,
    actualOldComponentCoordinates432,actualOldUsedCoordinates432,Finset.mem_biUnion]
  aesop

theorem actualFirstAugmentedGasMemberCoordinate432(c:Comp)(v:Key)(hv:v∈c.1)
    (i:I)(hi:i∈zread v):
    p (⟨i,Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hi⟩⟩:Used)=c:=by
  have hh:=actualUsedCoordinateSameComponent N M L cutN D
    (actualPhysicalComponentOf N M L cutN Aug D) (actualFirstNativeUsedSite432 N cutF) w zread
    (actualPhysicalComponentOf_exact N M L cutN Aug D)
    (actualFirstAugmentedGasWindowReceipt432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T)
    (⟨i,Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hi⟩⟩:Used) v hi
  exact hh.trans (actualVertexMemberComponent N M L cutN Aug D c v hv)

def actualFirstAugmentedGasLocalUsedEquiv432(c:Comp):
    (actualFirstAugmentedGasLocalUsed432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T c)≃
      {i:Used // p i=c} where
  toFun i:=by
    have hi:=Finset.mem_biUnion.mp i.property
    obtain ⟨v,hv,hi⟩:=hi
    exact ⟨⟨i.val,Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hi⟩⟩,
      actualFirstAugmentedGasMemberCoordinate432 N M L cutF cutN w F CF CC
        Bank n oldRead routeRead T c v hv i.val hi⟩
  invFun j:=by
    obtain ⟨v,_,hi⟩:=Finset.mem_biUnion.mp j.val.property
    have he:=actualUsedCoordinateSameComponent N M L cutN D
      (actualPhysicalComponentOf N M L cutN Aug D) (actualFirstNativeUsedSite432 N cutF) w zread
      (actualPhysicalComponentOf_exact N M L cutN Aug D)
      (actualFirstAugmentedGasWindowReceipt432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T)
      j.val v hi
    have hc:actualPhysicalComponentOf N M L cutN Aug D v=c:=he.symm.trans j.property
    have hv:v∈c.1:=by
      rw [←hc]
      exact actualSelectedGasComponent_self N M L cutN Aug D v
    exact ⟨j.val.val,Finset.mem_biUnion.mpr ⟨v,hv,hi⟩⟩
  left_inv i:=by apply Subtype.ext; rfl
  right_inv j:=by apply Subtype.ext;apply Subtype.ext;rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstAugmentedGasLocalUsedEquiv432
