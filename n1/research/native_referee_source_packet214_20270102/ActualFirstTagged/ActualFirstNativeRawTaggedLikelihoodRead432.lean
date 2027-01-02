import ActualOldNativeFirstSignedRawMIDRead432
import ActualOldNativeRawReverseLikelihoodKeys432
import ActualOldNativeRawSharedSiteGeometry432


/-! Exact original FIRST reference tag type declaration from
ActualLemma11ReferenceComponentArrays432 (tree/frame/connector).
The tree has unit mass; frame/connector use the genuine complete
MID raw relative likelihood, with exact native Site rebind. No
new hard-noise tag and both hard halves retained. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
noncomputable section
inductive ActualReferenceTag (M:ℕ+) where
  | tree (y:NativeSite M.val)
  | frame (y:NativeSite M.val)
  | connector (y:NativeSite M.val)(μ:Fin 4)
  deriving DecidableEq,Fintype
variable (N M:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order)
 (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

def actualFirstRawReferenceLikelihood432
    (U:Paper.GaugeField (N*2))(a:Site M.val→TagA)(b:Link M.val→TagB):
    ActualReferenceTag M→ℝ
  | .tree _=>1
  | .frame y=>actualOldNativeRawReverseLikelihoodKey432 G (actualFirstRawMIDConfig432 N cutN U) a b (y,none)
  | .connector y j=>actualOldNativeRawReverseLikelihoodKey432 G (actualFirstRawMIDConfig432 N cutN U) a b (y,some j)

def actualFirstRawReferenceLikelihoodReads432:ActualReferenceTag M→Finset (Link (N*2).val)
  | .tree _=>∅
  | .frame y=>actualFirstRawMIDLikelihoodReads432 N M cutF cutN G (fromNativeSite y,none)
  | .connector y j=>actualFirstRawMIDLikelihoodReads432 N M cutF cutN G (fromNativeSite y,some j)

theorem actualFirstRawReferenceLikelihoodReadEq432
    (U V:Paper.GaugeField (N*2))(a:Site M.val→TagA)(b:Link M.val→TagB)
    (k:ActualReferenceTag M)
    (hr:∀q∈actualFirstRawReferenceLikelihoodReads432 N M cutF cutN G k,
       sourceConfig (N*2) cutF U q=sourceConfig (N*2) cutF V q):
    actualFirstRawReferenceLikelihood432 N M cutN G U a b k=
    actualFirstRawReferenceLikelihood432 N M cutN G V a b k:=by
  cases k with
  | tree y=>rfl
  | frame y=>exact actualFirstRawMIDLikelihoodReadEq432 N M cutF cutN G U V a b (fromNativeSite y,none) hr
  | connector y j=>exact actualFirstRawMIDLikelihoodReadEq432 N M cutF cutN G U V a b (fromNativeSite y,some j) hr

theorem actualFirstRawReferenceLikelihoodProductReadEq432
    (U V:Paper.GaugeField (N*2))(a:Site M.val→TagA)(b:Link M.val→TagB)
    (K:Finset (ActualReferenceTag M))
    (hr:∀q∈K.biUnion (actualFirstRawReferenceLikelihoodReads432 N M cutF cutN G),
       sourceConfig (N*2) cutF U q=sourceConfig (N*2) cutF V q):
    (∏ k∈K,(actualFirstRawReferenceLikelihood432 N M cutN G U a b k:ℂ))=
    ∏ k∈K,(actualFirstRawReferenceLikelihood432 N M cutN G V a b k:ℂ):=by
  classical
  apply Finset.prod_congr rfl
  intro k hk
  rw [actualFirstRawReferenceLikelihoodReadEq432 N M cutF cutN G U V a b k
    (fun q hq=>hr q (Finset.mem_biUnion.mpr ⟨k,hk,hq⟩))]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawReferenceLikelihoodReadEq432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawReferenceLikelihoodProductReadEq432





/-! FIRST raw Q on the same original shared protected physical site
table and step.L/J tag geometry. The live MID field is the literal
two-hard-link raw product, not the copied chosen frame. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local notation "Geometry" => (actualOldNativeRawSharedSiteGeometry432 (step:=step) (hNM:=hNM) T
  axialDecode member decode δF δQ Cn)

def actualFirstNativeRawTaggedLikelihood432(U:Paper.GaugeField (N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB):ActualReferenceTag M→ℝ:=
  actualFirstRawReferenceLikelihood432 N M cutN Geometry U a b

theorem actualFirstNativeRawTaggedLikelihoodProductReadEq432
    (U V:Paper.GaugeField (N*2))(a:Site M.val→TagA)(b:Link M.val→TagB)
    (K:Finset (ActualReferenceTag M))
    (hr:∀q∈K.biUnion (actualFirstRawReferenceLikelihoodReads432 N M cutF cutN Geometry),
      sourceConfig (N*2) cutF U q=sourceConfig (N*2) cutF V q):
    (∏ k∈K,(actualFirstNativeRawTaggedLikelihood432 N M step hNM cutN T
      axialDecode member decode δF δQ Cn U a b k:ℂ))=
    ∏ k∈K,(actualFirstNativeRawTaggedLikelihood432 N M step hNM cutN T
      axialDecode member decode δF δQ Cn V a b k:ℂ):=by
  exact actualFirstRawReferenceLikelihoodProductReadEq432 N M cutF cutN Geometry U V a b K hr
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawTaggedLikelihoodProductReadEq432
