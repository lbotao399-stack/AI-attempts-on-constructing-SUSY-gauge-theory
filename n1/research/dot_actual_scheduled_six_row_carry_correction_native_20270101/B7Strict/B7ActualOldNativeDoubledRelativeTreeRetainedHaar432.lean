import B7ActualOldNativeDoubledRelativeTreeGaugeMeasure432

/-! Actual retained l and proof-tree/free Haar coordinates on the SAME raw field.
The tree-gauged alpha coordinates are exactly its original two-hop links. -/
noncomputable section
namespace B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]
local instance : Fintype (TreeEdge n):=Fintype.ofFinite _
local instance : Fintype (FreeEdge n):=Fintype.ofFinite _

def alphaFree (e:Link n):FreeEdge n:=⟨alpha e,alpha_not_tree e⟩
theorem alphaFree_inj : Function.Injective (alphaFree (n:=n)):=by
  intro x y h
  exact alpha_injective (congrArg Subtype.val h)

abbrev OtherFree (n:ℕ)[NeZero n][n.AtLeastTwo] :=
  {e:FreeEdge n//e∉Set.range (alphaFree (n:=n))}
local instance : Fintype (OtherFree n):=Fintype.ofFinite _

def freePartition : Link n⊕OtherFree n≃FreeEdge n :=
  Equiv.ofBijective (Sum.elim alphaFree Subtype.val) (by
    constructor
    · intro x y h
      rcases x with a|a <;> rcases y with b|b
      · exact congrArg Sum.inl (alphaFree_inj h)
      · exact False.elim (b.property ⟨a,h⟩)
      · exact False.elim (a.property ⟨b,h.symm⟩)
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro e
      by_cases h:e∈Set.range alphaFree
      · obtain ⟨a,rfl⟩:=h
        exact ⟨.inl a,rfl⟩
      · exact ⟨.inr ⟨e,h⟩,rfl⟩)

abbrev otherFreeMeasure : Measure (OtherFree n→SU2):=Measure.pi (fun _=>gaugeHaar)

def freeRetainedEquiv : (FreeEdge n→SU2) ≃ᵐ Config n×(OtherFree n→SU2) :=
  (MeasurableEquiv.piCongrLeft (fun _ : FreeEdge n=>SU2) freePartition).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Link n⊕OtherFree n=>SU2))

theorem freeRetainedMeasure :
    MeasurePreserving (freeRetainedEquiv (n:=n)) freeMeasure
      ((linkMeasure n).prod otherFreeMeasure) := by
  have h0:= (measurePreserving_piCongrLeft (fun _ : FreeEdge n=>gaugeHaar) (freePartition (n:=n))).symm
    (MeasurableEquiv.piCongrLeft (fun _ : FreeEdge n=>SU2) freePartition)
  have h1:=measurePreserving_sumPiEquivProdPi (fun _ : Link n⊕OtherFree n=>gaugeHaar)
  convert h1.comp h0 using 1 <;> rfl

abbrev TreeAux (n:ℕ)[NeZero n][n.AtLeastTwo] :=
  (TreeEdge n→SU2)×(OtherFree n→SU2)
abbrev treeAuxMeasure : Measure (TreeAux n):=treeMeasure.prod otherFreeMeasure

local instance : IsProbabilityMeasure (linkMeasure n):=by unfold linkMeasure; infer_instance
local instance : IsProbabilityMeasure (otherFreeMeasure (n:=n)):=by unfold otherFreeMeasure; infer_instance
local instance : IsProbabilityMeasure (treeMeasure (n:=n)):=by unfold treeMeasure; infer_instance

def relativeRetainedEquiv : Config (2*n) ≃ᵐ Config n×TreeAux n :=
  (treeGaugeCoordinates (n:=n)).trans
    ((MeasurableEquiv.refl _).prodCongr freeRetainedEquiv) |>.trans
    (MeasurableEquiv.prodAssoc.symm.trans
      (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _)).trans
        MeasurableEquiv.prodAssoc))

theorem actual_relative_retained_measure :
    MeasurePreserving (relativeRetainedEquiv (n:=n)) (linkMeasure (2*n))
      ((linkMeasure n).prod treeAuxMeasure) := by
  have h0:=actual_tree_gauge_measure (n:=n)
  have h1:=(MeasurePreserving.id (treeMeasure (n:=n))).prod (freeRetainedMeasure (n:=n))
  have h2:=(measurePreserving_prodAssoc (treeMeasure (n:=n)) (linkMeasure n) (otherFreeMeasure (n:=n))).symm
    (MeasurableEquiv.prodAssoc : ((TreeEdge n→SU2)×Config n)×(OtherFree n→SU2) ≃ᵐ
      (TreeEdge n→SU2)×(Config n×(OtherFree n→SU2)))
  have h3:=(Measure.measurePreserving_swap (μ:=treeMeasure (n:=n)) (ν:=linkMeasure n)).prod
      (MeasurePreserving.id (otherFreeMeasure (n:=n)))
  have h4:=measurePreserving_prodAssoc (linkMeasure n) (treeMeasure (n:=n)) (otherFreeMeasure (n:=n))
  convert h4.comp (h3.comp (h2.comp (h1.comp h0))) using 1 <;> rfl

theorem relativeRetained_first (U:Config (2*n))(e:Link n):
    (relativeRetainedEquiv U).1 e=centerLinks U e:=by
  change (treeGaugeCoordinates U).2 (alphaFree e)=centerLinks U e
  rw [treeGaugeCoordinates_second]
  exact relativeGaugeField_alpha U e

end B7ActualOldNativeDoubledNode
