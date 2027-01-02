import ActualLemma11ReferenceComponentArrays432
import ActualOccupiedInstructionReceiptNormalized432
import ActualChronologicalConnectedFullBank432
import ActualOwnerOriginalHeldHaar432
import ActualOldNativeFineCenterCore432

/-! Corrected first RAW repair reference-law source candidate.
Original Repair §1 draws independent Haar site frames on EACH
reference lattice in addition to the single correlated instruction
field there. Add their literal physical keys to pure-gauge
frozen/tree/frame/connector references. Do not reinterpret repair
instruction colors as independent Haar/tag keys. Actual support
overlap on projected output sites determines the owner fiber.
Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open Step17Source.Occupied.Reindex
open MeasureTheory
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- Corrected first repair source: raw fine frames are on the
actual (N*2) native gauge lattice, not MID N. Coarse frames are
on actual external M. Original gauge tree/frame/connector and
frozen references remain distinct. -/
abbrev ActualFirstRawOccupiedReferenceKey432:=
  ActualReferenceKey N M⊕(Site (N*2).val⊕Site M.val)

def actualFirstRawOccupiedReferenceAnchor432 (k:ActualFirstRawOccupiedReferenceKey432 N M):
    NativeSite M.val:=
  match k with
  | .inl q=>actualReferenceAnchor N M L cutN q
  | .inr (.inl x)=>compoundNativeParent N M L cutN (siteEquiv (N*2) cutF x)
  | .inr (.inr y)=>toNativeSite y

variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (S:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (read:ActualSelectedGasKey S→Finset (ActualFirstRawOccupiedReferenceKey432 N M))

def actualFirstRawUsedOccupiedReferenceKeys432:Finset (ActualFirstRawOccupiedReferenceKey432 N M):=
  Finset.univ.biUnion read

theorem actualFirstRawOccupiedReferenceWitness432 (k:actualFirstRawUsedOccupiedReferenceKeys432 N M S read):
    ∃i:ActualSelectedGasKey S,k.1∈read i:=by
  obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp k.2
  exact ⟨i,hi⟩

def actualFirstRawOccupiedReferenceOccurrence432 (k:actualFirstRawUsedOccupiedReferenceKeys432 N M S read):
    ActualSelectedGasKey S:=Classical.choose (actualFirstRawOccupiedReferenceWitness432 N M S read k)

def actualFirstRawOccupiedReferenceOwner432 (k:actualFirstRawUsedOccupiedReferenceKeys432 N M S read):
    ActualPhysicalComponent N M L cutN S D:=
  actualPhysicalComponentOf N M L cutN S D (actualFirstRawOccupiedReferenceOccurrence432 N M S read k)

/-- Complete repair record reads require actual projected support
membership, not arbitrary local ownership. Any two true readers
of one Haar site frame necessarily lie in the same component. -/
theorem actualFirstRawOccupiedReferenceOwner432_exact
    (hRead:∀i k,k∈read i→actualFirstRawOccupiedReferenceAnchor432 N M L cutF cutN k∈
      projectedDecoratedSupport N M L cutN (D i))
    (k:actualFirstRawUsedOccupiedReferenceKeys432 N M S read)(i:ActualSelectedGasKey S)(hi:k.1∈read i):
    actualFirstRawOccupiedReferenceOwner432 N M L cutN S D read k=
      actualPhysicalComponentOf N M L cutN S D i:=by
  apply (actualPhysicalComponentOf_exact N M L cutN S D _ _).mpr
  exact actualProjectedSharedRead_join N M L cutN D _ _
    (actualFirstRawOccupiedReferenceAnchor432 N M L cutF cutN k.1)
    (hRead _ _ (Classical.choose_spec (actualFirstRawOccupiedReferenceWitness432 N M S read k)))
    (hRead i _ hi)

variable (TagValue:ActualReferenceTag M→Type*)[∀t,MeasurableSpace (TagValue t)]
variable (tagLaw:∀t,Measure (TagValue t))[∀t,IsProbabilityMeasure (tagLaw t)]

def actualFirstRawOccupiedReferenceValue432 (k:ActualFirstRawOccupiedReferenceKey432 N M):Type*:=
  match k with
  | .inl q=>actualReferenceValue N M TagValue q
  | .inr _=>HeldHaar.OldSU2

instance (k:ActualFirstRawOccupiedReferenceKey432 N M):MeasurableSpace (actualFirstRawOccupiedReferenceValue432 N M TagValue k):=by
  cases k <;> exact inferInstanceAs (MeasurableSpace _)

def actualFirstRawOccupiedReferenceMeasure432 (k:ActualFirstRawOccupiedReferenceKey432 N M):
    Measure (actualFirstRawOccupiedReferenceValue432 N M TagValue k):=
  match k with
  | .inl q=>actualReferenceMeasure N M TagValue tagLaw q
  | .inr _=>HeldHaar.oldHaar

instance (k:ActualFirstRawOccupiedReferenceKey432 N M):IsProbabilityMeasure
    (actualFirstRawOccupiedReferenceMeasure432 N M TagValue tagLaw k):=by
  cases k <;> exact inferInstanceAs (IsProbabilityMeasure _)

abbrev FirstRawUsedOccupiedRef432:=actualFirstRawUsedOccupiedReferenceKeys432 N M S read
abbrev FirstRawOccupiedPhysicalComp432:=ActualPhysicalComponent N M L cutN S D
abbrev FirstRawLocalOccupiedRefKey432 (c:FirstRawOccupiedPhysicalComp432 N M L cutN S D):=
  {k:FirstRawUsedOccupiedRef432 N M S read//actualFirstRawOccupiedReferenceOwner432 N M L cutN S D read k=c}

abbrev ActualFirstRawLocalOccupiedReference432 (c:FirstRawOccupiedPhysicalComp432 N M L cutN S D):=
  ∀k:FirstRawLocalOccupiedRefKey432 N M L cutN S D read c,actualFirstRawOccupiedReferenceValue432 N M TagValue k.1.1

def actualFirstRawLocalOccupiedReferenceMeasure432 (c:FirstRawOccupiedPhysicalComp432 N M L cutN S D):
    Measure (ActualFirstRawLocalOccupiedReference432 N M L cutN S D read TagValue c):=
  Measure.pi (fun k=>actualFirstRawOccupiedReferenceMeasure432 N M TagValue tagLaw k.1.1)

instance (c:FirstRawOccupiedPhysicalComp432 N M L cutN S D):IsProbabilityMeasure
    (actualFirstRawLocalOccupiedReferenceMeasure432 N M L cutN S D read TagValue tagLaw c):=by
  unfold actualFirstRawLocalOccupiedReferenceMeasure432
  infer_instance

/-- Same actual augmented Haar/reference arrays regroup by every
physical component, including two-lattice occupied repair frames.
Any full local integrand may use these actual frame values jointly. -/
theorem actualFirstRawAugmentedReferenceFiberIntegral432
    (f:∀c:FirstRawOccupiedPhysicalComp432 N M L cutN S D,
      ActualFirstRawLocalOccupiedReference432 N M L cutN S D read TagValue c→ℂ):
    (∫x:∀i:FirstRawUsedOccupiedRef432 N M S read,actualFirstRawOccupiedReferenceValue432 N M TagValue i.1,
      ∏c:FirstRawOccupiedPhysicalComp432 N M L cutN S D,f c (fun i=>x i.1)
      ∂Measure.pi (fun i=>actualFirstRawOccupiedReferenceMeasure432 N M TagValue tagLaw i.1))=
    ∏c:FirstRawOccupiedPhysicalComp432 N M L cutN S D,
      ∫x, f c x ∂actualFirstRawLocalOccupiedReferenceMeasure432 N M L cutN S D read TagValue tagLaw c:=by
  classical
  let p:=actualFirstRawOccupiedReferenceOwner432 N M L cutN S D read
  let e:=Equiv.sigmaFiberEquiv p
  let X:=fun i:FirstRawUsedOccupiedRef432 N M S read=>actualFirstRawOccupiedReferenceValue432 N M TagValue i.1
  let μ:=fun i:FirstRawUsedOccupiedRef432 N M S read=>actualFirstRawOccupiedReferenceMeasure432 N M TagValue tagLaw i.1
  let g:=fun x:∀i:FirstRawUsedOccupiedRef432 N M S read,X i=>∏c,f c (fun i=>x i.1)
  have hp:=measurePreserving_piCongrLeft (α:=X) μ e
  change (∫x,g x ∂Measure.pi μ)=_
  rw [←hp.integral_comp' g]
  exact actualComponentReferenceIntegral (fun _ i=>X i.1) (fun _ i=>μ i.1) f

end Step17Source.Occupied.HardTwo
