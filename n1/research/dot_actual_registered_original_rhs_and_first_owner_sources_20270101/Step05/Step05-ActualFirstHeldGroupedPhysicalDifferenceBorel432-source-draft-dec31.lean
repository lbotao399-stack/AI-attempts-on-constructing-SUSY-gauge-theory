import Step05ActualFirstHeldCompressionKTPathBorel432
import Step05ActualFirstPaperTransportBandBorel432

/-! Whole original color grouped raw/flat output, true joined
numerical path and its canonical transport kept in the same
original lifted read union. Exact raw−transportedFlat before
color entry resolution. The corrected compression residual has
the opposite sign. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z I J:Type*}[MeasurableSpace Z]{N M:ℕ+}{Read:Type}
local notation "HB" => ActualFirstHeldCountableColorPath432
open ActualFirstHeldCountableColorPath432
variable (raw flat:HB Z I J Read)(shape:∀i j,raw.shape.Path i j≃flat.shape.Path i j)
variable (site:I→Paper.Lattice N)(X:Z→Paper.GaugeField N)(z0:Z)
variable (readF:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)

def actualFirstHeldGroupedEndDifference432:HB Z I J Read where
  shape:=actualGroupedEndDifference raw.shape flat.shape shape site (X z0) readF a
  coeff z i j p:=raw.coeff z i j p-flat.coeff z i j (shape i j p)*
    Paper.adjoint (actualOccupiedPaperTransport (X z) (site i)
      (canonicalRoute (raw.shape.lift i j p)))

theorem actualFirstHeldGroupedEndDifferenceAt432 (z:Z):
    (actualFirstHeldGroupedEndDifference432 raw flat shape site X z0 readF a).at z=
      actualGroupedEndDifference (raw.at z) (flat.at z) shape site (X z) readF a:=rfl

theorem actualFirstHeldGroupedEndDifferenceBorel432
    (hraw:raw.borel)(hflat:flat.borel)(hX:∀e,Measurable (fun z=>X z e)):
    (actualFirstHeldGroupedEndDifference432 raw flat shape site X z0 readF a).borel:=by
  intro i j p b c
  simp only [actualFirstHeldGroupedEndDifference432,Matrix.sub_apply,Matrix.mul_apply]
  exact (hraw i j p b c).sub (Finset.measurable_sum _ (fun d _=>
    (hflat i j (shape i j p) b d).mul (actualFirstPaperTransportAdjointBorel432 X hX
      (site i) (canonicalRoute (raw.shape.lift i j p)) d c)))

variable (R0 F0:HB Z (SpinCompression N M) (SpinCompression N M) Read)
variable (equiv:∀i j,R0.shape.Path i j≃F0.shape.Path i j)
variable (liftEq:∀i j p,R0.shape.lift i j p=F0.shape.lift i j (equiv i j p))
variable (L:ℕ)

def actualFirstHeldCompressionGroupedResidual432:
    HB Z (SpinCompression N M) (SpinCompression N M) Read:=
  scale (-1) (actualFirstHeldGroupedEndDifference432 R0 F0 equiv
    (actualSpinCompressionFineSite L) X z0 readF a)

theorem actualFirstHeldCompressionGroupedResidualBorel432
    (hr:R0.borel)(hf:F0.borel)(hX:∀e,Measurable (fun z=>X z e)):
    (actualFirstHeldCompressionGroupedResidual432 X z0 readF a R0 F0 equiv L).borel:=
  scale_borel _ _ (actualFirstHeldGroupedEndDifferenceBorel432 R0 F0 equiv
    (actualSpinCompressionFineSite L) X z0 readF a hr hf hX)

/-- Actual residual path coefficient is the original flat-raw
sign, not a second subtraction or extra AP. True same lift retained. -/
theorem actualFirstHeldCompressionGroupedResidualCoeff432 (z:Z)(i j:SpinCompression N M)
    (p:R0.shape.Path i j):
    (actualFirstHeldCompressionGroupedResidual432 X z0 readF a R0 F0 equiv L).coeff z i j p=
      (actualCompressionGroupedResidual
        ⟨R0.at z,F0.at z,equiv,liftEq⟩ L (X z) readF a).coeff i j p:=by
  simp only [actualFirstHeldCompressionGroupedResidual432,scale,actualFirstHeldGroupedEndDifference432,
    actualCompressionGroupedResidual,ActualFirstHeldCountableColorPath432.at]
  module

theorem actualFirstHeldCompressionGroupedResidualWeight432 (z:Z)(i j:SpinCompression N M)
    (p:R0.shape.Path i j):
    (actualFirstHeldCompressionGroupedResidual432 X z0 readF a R0 F0 equiv L).shape.weight i j p=
      (actualCompressionGroupedResidual ⟨R0.at z,F0.at z,equiv,liftEq⟩ L (X z) readF a).weight i j p:=rfl

theorem actualFirstHeldCompressionGroupedResidualReads432 (z:Z)(i j:SpinCompression N M)
    (p:R0.shape.Path i j):
    (actualFirstHeldCompressionGroupedResidual432 X z0 readF a R0 F0 equiv L).shape.reads i j p=
      (actualCompressionGroupedResidual ⟨R0.at z,F0.at z,equiv,liftEq⟩ L (X z) readF a).reads i j p:=rfl

/-- A literal residual bank whose at identity is definitional. It
keeps the exact original paired raw/flat path and same-lift receipt
rather than representing the opposite sign through another wrapper. -/
def actualFirstHeldOriginalCompressionResidual432:
    HB Z (SpinCompression N M) (SpinCompression N M) Read where
  shape:=actualCompressionGroupedResidual ⟨R0.shape,F0.shape,equiv,liftEq⟩ L (X z0) readF a
  coeff z i j p:=(actualCompressionGroupedResidual
    ⟨R0.at z,F0.at z,equiv,liftEq⟩ L (X z) readF a).coeff i j p

theorem actualFirstHeldOriginalCompressionResidualAt432(z:Z):
    (actualFirstHeldOriginalCompressionResidual432 X z0 readF a R0 F0 equiv liftEq L).at z=
      actualCompressionGroupedResidual ⟨R0.at z,F0.at z,equiv,liftEq⟩ L (X z) readF a:=rfl

theorem actualFirstHeldOriginalCompressionResidualBorel432
    (hr:R0.borel)(hf:F0.borel)(hX:∀e,Measurable (fun z=>X z e)):
    (actualFirstHeldOriginalCompressionResidual432 X z0 readF a R0 F0 equiv liftEq L).borel:=by
  intro i j p b c
  simp only [actualFirstHeldOriginalCompressionResidual432,actualCompressionGroupedResidual,
    Matrix.sub_apply,Matrix.mul_apply,ActualFirstHeldCountableColorPath432.at]
  exact (Finset.measurable_sum _ (fun d _=>(hf i j (equiv i j p) b d).mul
    (actualFirstPaperTransportAdjointBorel432 X hX (actualSpinCompressionFineSite L i)
      (canonicalRoute (R0.shape.lift i j p)) d c))).sub (hr i j p b c)


variable (G0 Gflat:HB Z (SpinSite M) (SpinSite M) Read)
variable (geq:∀i j,G0.shape.Path i j≃Gflat.shape.Path i j)
variable (Us:Z→Paper.GaugeField M)(readC:(Paper.Lattice M×Fin 4)→List Read)

def actualFirstHeldGroupedOutputGraph432:
    HB Z (SpinSite M) (SpinSite M) Read where
  shape:=actualColorGroupedOutputGraph G0.shape Gflat.shape geq L (Us z0) readC a
  coeff z i j p:=(actualColorGroupedOutputGraph (G0.at z) (Gflat.at z) geq L (Us z) readC a).coeff i j p

theorem actualFirstHeldGroupedOutputGraphAt432 (z:Z):
    (actualFirstHeldGroupedOutputGraph432 z0 a L G0 Gflat geq Us readC).at z=
      actualColorGroupedOutputGraph (G0.at z) (Gflat.at z) geq L (Us z) readC a:=rfl

theorem actualFirstHeldGroupedOutputGraphBorel432
    (hG:G0.borel)(hF:Gflat.borel)(hUs:∀e,Measurable (fun z=>Us z e)):
    (actualFirstHeldGroupedOutputGraph432 z0 a L G0 Gflat geq Us readC).borel:=by
  intro i j p b c
  simp only [actualFirstHeldGroupedOutputGraph432,actualColorGroupedOutputGraph,
    Matrix.sub_apply,Matrix.mul_apply,ActualFirstHeldCountableColorPath432.at]
  exact (hG i j p b c).sub (Finset.measurable_sum _ (fun d _=>
    (hF i j (geq i j p) b d).mul (actualFirstPaperTransportAdjointBorel432 Us hUs i.1
      (canonicalRoute (fun μ=>G0.shape.lift i j p μ/(L:ℤ))) d c)))


end
end Step17Source.Occupied.Marked
