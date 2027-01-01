import ActualLemma11ReferenceComponentArrays432
import ActualOccupiedInstructionReceiptNormalized432
import ActualChronologicalConnectedFullBank432

/-! Occupied Repair §1 draws independent Haar site frames on EACH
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
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)

/-- Fine occupied repair site is on actual MID fermion lattice of
first compound; ordinary step uses the same actual fine parent.
Coarse repair frame has native output root. Distinct from pure
gauge frame choice tag, and independent on the two lattices. -/
abbrev ActualOccupiedReferenceKey:=
  ActualReferenceKey N M⊕(Paper.Lattice N⊕NativeSite M.val)

def actualOccupiedReferenceAnchor (k:ActualOccupiedReferenceKey N M):
    NativeSite M.val:=
  match k with
  | .inl q=>actualReferenceAnchor N M L cutN q
  | .inr (.inl x)=>compoundNativeParent N M L cutN (Paper.fineSite x)
  | .inr (.inr y)=>y

variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (S:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (read:ActualSelectedGasKey S→Finset (ActualOccupiedReferenceKey N M))

def actualUsedOccupiedReferenceKeys:Finset (ActualOccupiedReferenceKey N M):=
  Finset.univ.biUnion read

theorem actualOccupiedReferenceWitness (k:actualUsedOccupiedReferenceKeys N M S read):
    ∃i:ActualSelectedGasKey S,k.1∈read i:=by
  obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp k.2
  exact ⟨i,hi⟩

def actualOccupiedReferenceOccurrence (k:actualUsedOccupiedReferenceKeys N M S read):
    ActualSelectedGasKey S:=Classical.choose (actualOccupiedReferenceWitness N M S read k)

def actualOccupiedReferenceOwner (k:actualUsedOccupiedReferenceKeys N M S read):
    ActualPhysicalComponent N M L cutN S D:=
  actualPhysicalComponentOf N M L cutN S D (actualOccupiedReferenceOccurrence N M S read k)

/-- Complete repair record reads require actual projected support
membership, not arbitrary local ownership. Any two true readers
of one Haar site frame necessarily lie in the same component. -/
theorem actualOccupiedReferenceOwner_exact
    (hRead:∀i k,k∈read i→actualOccupiedReferenceAnchor N M L cutN k∈
      projectedDecoratedSupport N M L cutN (D i))
    (k:actualUsedOccupiedReferenceKeys N M S read)(i:ActualSelectedGasKey S)(hi:k.1∈read i):
    actualOccupiedReferenceOwner N M L cutN S D read k=
      actualPhysicalComponentOf N M L cutN S D i:=by
  apply (actualPhysicalComponentOf_exact N M L cutN S D _ _).mpr
  exact actualProjectedSharedRead_join N M L cutN D _ _
    (actualOccupiedReferenceAnchor N M L cutN k.1)
    (hRead _ _ (Classical.choose_spec (actualOccupiedReferenceWitness N M S read k)))
    (hRead i _ hi)

variable (TagValue:ActualReferenceTag M→Type*)[∀t,MeasurableSpace (TagValue t)]
variable (tagLaw:∀t,Measure (TagValue t))[∀t,IsProbabilityMeasure (tagLaw t)]

def actualOccupiedReferenceValue (k:ActualOccupiedReferenceKey N M):Type*:=
  match k with
  | .inl q=>actualReferenceValue N M TagValue q
  | .inr _=>Paper.SU2

instance (k:ActualOccupiedReferenceKey N M):MeasurableSpace (actualOccupiedReferenceValue N M TagValue k):=by
  cases k <;> exact inferInstanceAs (MeasurableSpace _)

def actualOccupiedReferenceMeasure (k:ActualOccupiedReferenceKey N M):
    Measure (actualOccupiedReferenceValue N M TagValue k):=
  match k with
  | .inl q=>actualReferenceMeasure N M TagValue tagLaw q
  | .inr _=>Paper.haar

instance (k:ActualOccupiedReferenceKey N M):IsProbabilityMeasure
    (actualOccupiedReferenceMeasure N M TagValue tagLaw k):=by
  cases k <;> exact inferInstanceAs (IsProbabilityMeasure _)

abbrev UsedOccupiedRef:=actualUsedOccupiedReferenceKeys N M S read
abbrev OccupiedPhysicalComp:=ActualPhysicalComponent N M L cutN S D
abbrev LocalOccupiedRefKey (c:OccupiedPhysicalComp N M L cutN S D):=
  {k:UsedOccupiedRef N M S read//actualOccupiedReferenceOwner N M L cutN S D read k=c}

abbrev ActualLocalOccupiedReference (c:OccupiedPhysicalComp N M L cutN S D):=
  ∀k:LocalOccupiedRefKey N M L cutN S D read c,actualOccupiedReferenceValue N M TagValue k.1.1

def actualLocalOccupiedReferenceMeasure (c:OccupiedPhysicalComp N M L cutN S D):
    Measure (ActualLocalOccupiedReference N M L cutN S D read TagValue c):=
  Measure.pi (fun k=>actualOccupiedReferenceMeasure N M TagValue tagLaw k.1.1)

instance (c:OccupiedPhysicalComp N M L cutN S D):IsProbabilityMeasure
    (actualLocalOccupiedReferenceMeasure N M L cutN S D read TagValue tagLaw c):=by
  unfold actualLocalOccupiedReferenceMeasure
  infer_instance

/-- Same actual augmented Haar/reference arrays regroup by every
physical component, including two-lattice occupied repair frames.
Any full local integrand may use these actual frame values jointly. -/
theorem actualAugmentedReferenceFiberIntegral
    (f:∀c:OccupiedPhysicalComp N M L cutN S D,
      ActualLocalOccupiedReference N M L cutN S D read TagValue c→ℂ):
    (∫x:∀i:UsedOccupiedRef N M S read,actualOccupiedReferenceValue N M TagValue i.1,
      ∏c:OccupiedPhysicalComp N M L cutN S D,f c (fun i=>x i.1)
      ∂Measure.pi (fun i=>actualOccupiedReferenceMeasure N M TagValue tagLaw i.1))=
    ∏c:OccupiedPhysicalComp N M L cutN S D,
      ∫x, f c x ∂actualLocalOccupiedReferenceMeasure N M L cutN S D read TagValue tagLaw c:=by
  classical
  let p:=actualOccupiedReferenceOwner N M L cutN S D read
  let e:=Equiv.sigmaFiberEquiv p
  let X:=fun i:UsedOccupiedRef N M S read=>actualOccupiedReferenceValue N M TagValue i.1
  let μ:=fun i:UsedOccupiedRef N M S read=>actualOccupiedReferenceMeasure N M TagValue tagLaw i.1
  let g:=fun x:∀i:UsedOccupiedRef N M S read,X i=>∏c,f c (fun i=>x i.1)
  have hp:=measurePreserving_piCongrLeft (α:=X) μ e
  change (∫x,g x ∂Measure.pi μ)=_
  rw [←hp.integral_comp' g]
  exact actualComponentReferenceIntegral (fun _ i=>X i.1) (fun _ i=>μ i.1) f

end Step17Source.Occupied.HardTwo
