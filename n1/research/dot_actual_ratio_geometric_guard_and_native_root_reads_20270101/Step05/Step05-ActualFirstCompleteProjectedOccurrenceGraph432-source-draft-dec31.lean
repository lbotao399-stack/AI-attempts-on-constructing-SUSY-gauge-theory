import Step05ActualFirstCompleteThreeGridRead432
import Step05ActualFirstCompoundWindowsNativeReindex432
import XuGap.OriginalMixedPackingComponents944

/-! Actual first physical three-grid complete projected support,
formed BEFORE overlapping actual original occurrence labels.
Explicit Z operands also contribute their true raw physical link
endpoints, so shared Used coordinates cannot hide in distinct Γ.
Neither arbitrary old one-grid parent nor unrecorded compatible
W callback is silently substituted. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
open Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local notation "RawLink" => Link (N*2).val
local notation "Y" => NativeSite M.val
def actualFirstRawParentSites432(e:RawLink):Finset Y:=
  {compoundNativeParent N M L cutN (siteEquiv (N*2) cutF e.1),
   compoundNativeParent N M L cutN (siteEquiv (N*2) cutF (advance e.1 e.2))}
def actualFirstCoarseLinkSites432(e:Link M.val):Finset Y:=
  {toNativeSite e.1,toNativeSite (advance e.1 e.2)}

variable {I:Type}[Fintype I][DecidableEq I]
structure ActualFirstCompleteSupportRecord432 where
  reads:List (ActualFirstPhysicalRead432 N M)
  guardRaw:Finset RawLink
  guardCoarse:Finset (Link M.val)
  structural:Finset Y
  explicitZ:Finset I

variable (D:ActualFirstCompatibleReadExpansion432 N M)
variable {FineCell CoarseCell:Type}(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (w:Windows I (RawLink×Fin 3))

def ActualFirstCompleteSupportRecord432.raw(r:ActualFirstCompleteSupportRecord432 N M (I:=I)):Finset RawLink:=
  actualFirstCompleteRawRead432 N M D cutF cutN F CF r.reads r.guardRaw
def ActualFirstCompleteSupportRecord432.coarse(r:ActualFirstCompleteSupportRecord432 N M (I:=I)):Finset(Link M.val):=
  actualFirstCompleteCoarseRead432 N M D CC L r.reads r.guardCoarse

def ActualFirstCompleteSupportRecord432.support
    (r:ActualFirstCompleteSupportRecord432 N M (I:=I)):Finset Y:=
  r.structural ∪
    ((r.raw D cutF cutN F CF).biUnion (actualFirstRawParentSites432 N M L cutF cutN)) ∪
    ((r.coarse D CC L).biUnion (actualFirstCoarseLinkSites432 M)) ∪
    ((ActualFirstPhysicalRead432.rawSiteSet N M r.reads).image
      (fun x=>compoundNativeParent N M L cutN (siteEquiv (N*2) cutF x))) ∪
    ((ActualFirstPhysicalRead432.midSiteSet N M r.reads).image (nativeCenteredParent (m:=M.val) L)) ∪
    ((ActualFirstPhysicalRead432.coarseSiteSet N M r.reads).image toNativeSite) ∪
    (r.explicitZ.biUnion (fun i=>actualFirstRawParentSites432 N M L cutF cutN (w.loc i).1))

theorem actualFirstExplicitZSupport432(r:ActualFirstCompleteSupportRecord432 N M (I:=I))
    (i:I)(hi:i∈r.explicitZ):
    actualFirstRawParentSites432 N M L cutF cutN (w.loc i).1⊆
      r.support D L cutF cutN F CF CC w:=by
  intro x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)

variable {Key:Type}[Fintype Key][DecidableEq Key]
variable (T:Key→ActualFirstCompleteSupportRecord432 N M (I:=I))
abbrev ActualFirstCompletePhysicalGraph432:=
  mixedPackingGraph944 (fun i=>(T i).support D L cutF cutN F CF CC w)
local notation "Comp"=>(ActualFirstCompletePhysicalGraph432 N M L cutF cutN D F CF CC w T).ConnectedComponent
def actualFirstOccurrenceComponent432(i:Key):Comp:=
  (ActualFirstCompletePhysicalGraph432 N M L cutF cutN D F CF CC w T).connectedComponentMk i

theorem actualFirstCompletePhysicalOverlap432(i j:Key)(x:Y)
    (hi:x∈(T i).support D L cutF cutN F CF CC w)
    (hj:x∈(T j).support D L cutF cutN F CF CC w):
    actualFirstOccurrenceComponent432 N M L cutF cutN D F CF CC w T i=
      actualFirstOccurrenceComponent432 N M L cutF cutN D F CF CC w T j:=by
  by_cases he:i=j
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.eq.mpr
      (show (ActualFirstCompletePhysicalGraph432 N M L cutF cutN D F CF CC w T).Adj i j from
        ⟨he,fun hd=>(Finset.disjoint_left.mp hd) hi hj⟩).reachable

def actualFirstCompleteMembers432(c:Comp):Finset Key:=
  Finset.univ.filter (fun i=>actualFirstOccurrenceComponent432 N M L cutF cutN D F CF CC w T i=c)
def actualFirstComponentRaw432(c:Comp):Finset RawLink:=
  (actualFirstCompleteMembers432 N M L cutF cutN D F CF CC w T c).biUnion
    (fun i=>(T i).raw D cutF cutN F CF)
def actualFirstComponentExplicitZ432(c:Comp):Finset I:=
  (actualFirstCompleteMembers432 N M L cutF cutN D F CF CC w T c).biUnion (fun i=>(T i).explicitZ)
def actualFirstComponentUsed432(c:Comp):Finset I:=
  actualOldComponentCoordinates432 w
    (actualFirstComponentRaw432 N M L cutF cutN D F CF CC w T c)
    (actualFirstComponentExplicitZ432 N M L cutF cutN D F CF CC w T c)

theorem actualFirstSharedExplicitZJoins432(i j:Key)(z:I)
    (hi:z∈(T i).explicitZ)(hj:z∈(T j).explicitZ):
    actualFirstOccurrenceComponent432 N M L cutF cutN D F CF CC w T i=
      actualFirstOccurrenceComponent432 N M L cutF cutN D F CF CC w T j:=by
  let e:RawLink:=(w.loc z).1
  let x:=compoundNativeParent N M L cutN (siteEquiv (N*2) cutF e.1)
  have hx:x∈actualFirstRawParentSites432 N M L cutF cutN e:=by
    simp [x,actualFirstRawParentSites432]
  exact actualFirstCompletePhysicalOverlap432 N M L cutF cutN D F CF CC w T i j x
    (actualFirstExplicitZSupport432 N M L cutF cutN D F CF CC w (T i) z hi hx)
    (actualFirstExplicitZSupport432 N M L cutF cutN D F CF CC w (T j) z hj hx)

/-- A single genuine component gets one principal Gaussian marginal.
Distinct Used sets do NOT imply Gaussian independence. This exact
marginal is valid once the component numerical coefficient is
shown to depend only on its complete actual read union. -/
theorem actualFirstComponentGaussian432 {RR:Type}[Fintype RR](c:Comp)
    (A:Rows (RawLink×Fin 3) RR)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (hC:(w.cov A).PosDef)
    (z:actualFirstComponentUsed432 N M L cutF cutN D F CF CC w T c→ℝ)
    (coeff:(actualFirstComponentUsed432 N M L cutF cutN D F CF CC w T c→ℝ)→ℂ):
    let used:=actualFirstComponentUsed432 N M L cutF cutN D F CF CC w T c
    (∫ u:{i:I // i∉used}→ℝ,coeff z*
      actualComplexDensity (y⁻¹ • (w.cov A)⁻¹) β
        (Sum.elim z u ∘ (actualUsedUnusedEquiv used).symm))=
      coeff z*actualComplexDensity (actualHeldLocalPrecision w A used y) β z:=by
  exact actualOldComponentGaussianFactor432 w A
    (actualFirstComponentRaw432 N M L cutF cutN D F CF CC w T c)
    (actualFirstComponentExplicitZ432 N M L cutF cutN D F CF CC w T c)
    y hy β hβ hC z coeff

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstSharedExplicitZJoins432
