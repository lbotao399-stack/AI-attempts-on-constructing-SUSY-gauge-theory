import B7ActualOldDoubledHaarProductMeasure432
import B7ActualOldUndividedFiberIntegral432

/-! Exact measurable coordinate equivalence retaining l and keeping all
auxiliary second-half/unused raw links. This is the same product Haar
coordinate result, now with literal inverse for undivided source fibers. -/
noncomputable section
namespace B7ActualOldDoubledHaarCoordinates
open MeasureTheory
variable {I J J0 K:Type*} [Fintype I] [Fintype J] [Fintype J0]
  [Group K] [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]

def pairProductMeas : (I→K)×(I→K) ≃ᵐ (I→K)×(I→K) where
  toEquiv := pairProduct
  measurable_toFun := measurable_fst.mul measurable_snd |>.prodMk measurable_snd
  measurable_invFun := measurable_fst.mul measurable_snd.inv |>.prodMk measurable_snd

def readSplitMeas (e:I⊕(I⊕J0)≃J) : (J→K) ≃ᵐ (I→K)×((I→K)×(J0→K)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : J=>K) e).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I⊕(I⊕J0)=>K)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (I→K))
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : I⊕J0=>K))))

def retainedEquiv (e:I⊕(I⊕J0)≃J) :
    (J→K) ≃ᵐ (I→K)×((I→K)×(J0→K)) :=
  (readSplitMeas e).trans
    (MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodCongr pairProductMeas
        (MeasurableEquiv.refl (J0→K))).trans MeasurableEquiv.prodAssoc))

theorem retained_first (e:I⊕(I⊕J0)≃J) (u:J→K) (i:I) :
    (retainedEquiv e u).1 i=u (e (.inl i))*u (e (.inr (.inl i))) := rfl

variable (m:Measure K) [IsProbabilityMeasure m] [Measure.IsMulRightInvariant m]

theorem retained_measure (e:I⊕(I⊕J0)≃J) :
    MeasurePreserving (retainedEquiv (K:=K) e) (piM m J)
      ((piM m I).prod ((piM m I).prod (piM m J0))) := by
  have hp := product_coordinates_measure m e
  have h := (measurePreserving_prodAssoc (piM m I) (piM m I) (piM m J0)).comp hp
  convert h using 1
  funext u
  rfl

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
theorem same_raw_source_fibers (e:I⊕(I⊕J0)≃J)
    (F:(J→K)→V)(hF:Integrable F (piM m J)) :
    ∫ u,F u ∂(piM m J) =
      ∫ l, ∫ a,F ((retainedEquiv e).symm (l,a))
        ∂((piM m I).prod (piM m J0)) ∂(piM m I) :=
  B7ActualOldUndividedFiber.raw_integral _ _ _ (retainedEquiv e)
    (retained_measure m e) F hF

end B7ActualOldDoubledHaarCoordinates
