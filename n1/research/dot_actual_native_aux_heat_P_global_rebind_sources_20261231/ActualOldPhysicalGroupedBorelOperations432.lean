import ActualOldPhysicalRectangularBorelOperations432

/-! Exact grouped raw-flat Borel numerical operations with
actual fixed lift and canonical transport. Signs differ in
compression residual vs output ends; no separate absolute
products or additional AP seam. Use same physical chart
and actual countable inverse labels. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {Z I J Read:Type}[MeasurableSpace Z]
variable {N M:ℕ+}
namespace ActualOldFixedPathBorel432

def groupedEnd(raw flat:ActualOldFixedPathBorel432 Z I J Read)
    (shape:∀i j,raw.Path i j≃flat.Path i j)
    (site:I→Paper.Lattice N)(U:Z→Paper.GaugeField N)
    (hU:∀e,Measurable (fun z=>U z e))
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualOldFixedPathBorel432 Z I J Read where
  Path:=raw.Path
  coeff z:=(actualGroupedEndDifference (raw.bank z) (flat.bank z) shape site (U z) readMap a).coeff
  lift:=raw.lift
  reads z:=(actualGroupedEndDifference (raw.bank z) (flat.bank z) shape site (U z) readMap a).reads
  weight z:=(actualGroupedEndDifference (raw.bank z) (flat.bank z) shape site (U z) readMap a).weight
  weight_nonneg z:=(actualGroupedEndDifference (raw.bank z) (flat.bank z) shape site (U z) readMap a).weight_nonneg
  measurableCoeff i j p b c:=by
    unfold actualGroupedEndDifference bank
    simp only [Matrix.sub_apply,Matrix.mul_apply]
    exact (raw.measurableCoeff i j p b c).sub
      (Finset.measurable_sum _ (fun d _=>
        (flat.measurableCoeff i j (shape i j p) b d).mul
          (actualOccupiedTransportAdjointEntry_measurable432 U hU (site i)
            (canonicalRoute (raw.lift i j p)) d c)))

def groupedCompression(raw flat:ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read)
    (shape:∀i j,raw.Path i j≃flat.Path i j)
    (sameLift:∀i j p,raw.lift i j p=flat.lift i j (shape i j p))
    (L:ℕ)(U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read where
  Path:=raw.Path
  coeff z:=(actualCompressionGroupedResidual ⟨raw.bank z,flat.bank z,shape,sameLift⟩ L (U z) readMap a).coeff
  lift:=raw.lift
  reads z:=(actualCompressionGroupedResidual ⟨raw.bank z,flat.bank z,shape,sameLift⟩ L (U z) readMap a).reads
  weight z:=(actualCompressionGroupedResidual ⟨raw.bank z,flat.bank z,shape,sameLift⟩ L (U z) readMap a).weight
  weight_nonneg z:=(actualCompressionGroupedResidual ⟨raw.bank z,flat.bank z,shape,sameLift⟩ L (U z) readMap a).weight_nonneg
  measurableCoeff i j p b c:=by
    unfold actualCompressionGroupedResidual bank
    simp only [Matrix.sub_apply,Matrix.mul_apply]
    exact (Finset.measurable_sum _ (fun d _=>
        (flat.measurableCoeff i j (shape i j p) b d).mul
          (actualOccupiedTransportAdjointEntry_measurable432 U hU (actualSpinCompressionFineSite L i)
            (canonicalRoute (raw.lift i j p)) d c))).sub (raw.measurableCoeff i j p b c)

def groupedOutputGraph(raw flat:ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite M) Read)
    (shape:∀i j,raw.Path i j≃flat.Path i j)(L:ℕ)
    (U:Z→Paper.GaugeField M)(hU:∀e,Measurable (fun z=>U z e))
    (readMap:(Paper.Lattice M×Fin 4)→List Read)(a:ℝ):
    ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite M) Read where
  Path:=raw.Path
  coeff z:=(actualColorGroupedOutputGraph (raw.bank z) (flat.bank z) shape L (U z) readMap a).coeff
  lift:=raw.lift
  reads z:=(actualColorGroupedOutputGraph (raw.bank z) (flat.bank z) shape L (U z) readMap a).reads
  weight z:=(actualColorGroupedOutputGraph (raw.bank z) (flat.bank z) shape L (U z) readMap a).weight
  weight_nonneg z:=(actualColorGroupedOutputGraph (raw.bank z) (flat.bank z) shape L (U z) readMap a).weight_nonneg
  measurableCoeff i j p b c:=by
    unfold actualColorGroupedOutputGraph bank
    simp only [Matrix.sub_apply,Matrix.mul_apply]
    exact (raw.measurableCoeff i j p b c).sub
      (Finset.measurable_sum _ (fun d _=>
        (flat.measurableCoeff i j (shape i j p) b d).mul
          (actualOccupiedTransportAdjointEntry_measurable432 U hU i.1
            (canonicalRoute (fun μ=>raw.lift i j p μ/(L:ℤ))) d c)))

def compressionProduct(S:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read)
    (P B:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read)
    (H:ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite M) Read)
    (wave contour:Z→ℂ)(hw:Measurable wave)(hc:Measurable contour)
    (A:ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read):=
  ((gram S P B H wave hw).add
    ((constant ActualCountableColorPath.one).scale (fun z=>-contour z) hc.neg)).mul A

def compressionInverse
    (A E:ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read):=
  A.mul (series (fun _ _=>1) (fun _=>measurable_const) (pow E))

@[simp] theorem groupedEnd_bank(raw flat:ActualOldFixedPathBorel432 Z I J Read)
    (shape:∀i j,raw.Path i j≃flat.Path i j)(site:I→Paper.Lattice N)
    (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)(z:Z):
    (groupedEnd raw flat shape site U hU readMap a).bank z=
      actualGroupedEndDifference (raw.bank z) (flat.bank z) shape site (U z) readMap a:=rfl
@[simp] theorem groupedCompression_bank(raw flat:ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read)
    (shape:∀i j,raw.Path i j≃flat.Path i j)
    (sameLift:∀i j p,raw.lift i j p=flat.lift i j (shape i j p))
    (L:ℕ)(U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)(z:Z):
    (groupedCompression raw flat shape sameLift L U hU readMap a).bank z=
      actualCompressionGroupedResidual ⟨raw.bank z,flat.bank z,shape,sameLift⟩ L (U z) readMap a:=rfl
@[simp] theorem compressionInverse_bank
    (A E:ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read)(z:Z):
    (compressionInverse A E).bank z=actualCompressionCountableInverse (A.bank z) (E.bank z):=by
  simp [compressionInverse,actualCompressionCountableInverse,pow_bank]

end ActualOldFixedPathBorel432
end
end Step17Source.Occupied.Marked
