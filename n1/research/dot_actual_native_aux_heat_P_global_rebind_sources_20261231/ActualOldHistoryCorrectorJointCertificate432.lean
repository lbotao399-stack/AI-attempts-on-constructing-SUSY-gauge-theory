import ActualOldHistoryCellInverseMeasurable432
import ActualOldHistoryPrimitiveBorelCertificate432

/-! Genuine moving contour parameter in actual fixed history
corrector certificate. Numerical coefficients are same actual
Fourier kernel (not fixed at ζ=0 or independently sampled).
All label types, physical lift and actual read registry fixed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Z:Type}[MeasurableSpace Z]
variable (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (cut:Paper.Lattice N)(readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)
variable (ζ:Z→ℂ)(hζ:Measurable ζ)
variable (hGram:∀i j:ActualCellCompression s.L,Measurable (fun p:Fin 4→ℝ=>
  if p∈physicalMomentumBox then actualOldHistoryCellGram432 hs s (fun μ=>(p μ:ℂ)) i j else 0))
variable (z0:Z)

def actualOldHistoryCorrectorJointBorel432:
    ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read where
  Path:=(actualOldHistoryCellCorrectorBank432 (M:=M) hs s (ζ z0) (U z0) cut readMap a).Path
  coeff z:=(actualOldHistoryCellCorrectorBank432 hs s (ζ z) (U z) cut readMap a).coeff
  lift:=(actualOldHistoryCellCorrectorBank432 hs s (ζ z0) (U z0) cut readMap a).lift
  reads z:=(actualOldHistoryCellCorrectorBank432 hs s (ζ z) (U z) cut readMap a).reads
  weight z:=(actualOldHistoryCellCorrectorBank432 hs s (ζ z) (U z) cut readMap a).weight
  weight_nonneg z:=(actualOldHistoryCellCorrectorBank432 hs s (ζ z) (U z) cut readMap a).weight_nonneg
  measurableCoeff i j p c d:=actualOldHistoryCorrectorPathJointMeasurable432 hs s ζ
    (actualOldHistoryCellContourKernelMeasurable432 hs s ζ hζ hGram)
    U hU cut readMap a i j p c d

theorem actualOldHistoryCorrectorJointBorelBank432(z:Z):
    (actualOldHistoryCorrectorJointBorel432 U hU hs s cut readMap a ζ hζ hGram z0).bank z=
      actualOldHistoryCellCorrectorBank432 (M:=M) hs s (ζ z) (U z) cut readMap a:=rfl

end
end Step17Source.Occupied.Marked
