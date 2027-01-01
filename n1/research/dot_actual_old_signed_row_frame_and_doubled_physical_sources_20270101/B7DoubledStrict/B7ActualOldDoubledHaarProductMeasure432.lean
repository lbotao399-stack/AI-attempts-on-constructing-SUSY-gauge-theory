import B7ActualOldDoubledHaarProductCoordinates432
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod

/-! Literal product Haar coordinate equivalence. The only probabilistic
input is right translation invariance of the actual one-link Haar measure. -/
noncomputable section
namespace B7ActualOldDoubledHaarCoordinates
open MeasureTheory
variable {I J J0 K:Type*} [Fintype I] [Fintype J] [Fintype J0]
  [Group K] [MeasurableSpace K] [MeasurableMul₂ K]
  (m : Measure K) [IsProbabilityMeasure m] [Measure.IsMulRightInvariant m]

abbrev piM (A:Type*) [Fintype A] := Measure.pi (fun _ : A => m)

theorem pair_product_measure :
    MeasurePreserving (@pairProduct I K _)
      ((piM m I).prod (piM m I)) ((piM m I).prod (piM m I)) := by
  exact measurePreserving_mul_prod (piM m I) (piM m I)

theorem read_split_measure (e:I⊕(I⊕J0) ≃ J) :
    MeasurePreserving (readSplit (K:=K) e) (piM m J)
      ((piM m I).prod ((piM m I).prod (piM m J0))) := by
  have h0 := (measurePreserving_piCongrLeft (fun _ : J=>m) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ : J=>K) e)
  have h1 := measurePreserving_sumPiEquivProdPi (fun _ : I⊕(I⊕J0)=>m)
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : I⊕J0=>m)
  have hh := ((MeasurePreserving.id (piM m I)).prod h2).comp (h1.comp h0)
  convert hh using 1
  funext u
  rfl

theorem product_coordinates_measure (e:I⊕(I⊕J0) ≃ J) :
    MeasurePreserving (productCoordinates (K:=K) e) (piM m J)
      (((piM m I).prod (piM m I)).prod (piM m J0)) := by
  have h0 := read_split_measure m e
  have h1 := (measurePreserving_prodAssoc (piM m I) (piM m I)
    (piM m J0)).symm (MeasurableEquiv.prodAssoc : ((I→K)×(I→K))×(J0→K) ≃ᵐ (I→K)×((I→K)×(J0→K)))
  have h2 := (pair_product_measure (I:=I) m).prod
    (MeasurePreserving.id (piM m J0))
  exact h2.comp (h1.comp h0)

end B7ActualOldDoubledHaarCoordinates
