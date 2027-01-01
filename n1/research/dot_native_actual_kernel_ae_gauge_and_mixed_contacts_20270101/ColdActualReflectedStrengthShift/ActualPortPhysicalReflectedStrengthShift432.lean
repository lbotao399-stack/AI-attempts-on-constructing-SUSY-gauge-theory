import ActualPortNativePauliCoefficientConj432
import ActualPortSignedMirrorSquareLabels432
import ActualPortPhysicalStrengthReflectedPath432
/-! The exact signed reflected physical temporal strength equals the
negative adjacent fine-basepoint forward Pauli strength with actual
native adjoint parallel transport. Spatial components use the same
reflected matter node. This is a microscopic identity, preserving
the half-spacing shift; no smooth continuum estimate. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 500000

def actualPortFineBaseStrength432 {N:Side}(U:Bkg (More N))(z:Site (More N))(i j:Axis)(a:Fin 3):ℂ:=
  actualPortNativePauliCoefficient432 (travel U z (square i j)) a

theorem actualPortPhysicalReflectedStrengthFirstShift432 {N:Side}(U:Bkg (More N))(x:Site N)
    (i j:Axis)(h:i≠j)(a:Fin 3):
    let y:=node (YM.CF.Fixed.partnerSite N i x)
    let z:=y-step i
    actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 (YM.CF.Fixed.reflConfig N i U)) x i j a =
      -∑b:Fin 3,actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 (U (z,i))⁻¹) a b *
        actualPortFineBaseStrength432 U z i j b:=by
  intro y z
  rw [actualPortPhysicalReflectedStrengthPath432]
  unfold actualPortPhysicalSignedStrength432
  change actualPortNativePauliCoefficient432 (travel U y ((square i j).map (·.rotate (Signed.mirror i)))) a=_
  rw [actualPortSignedMirrorSquareFirst432 U y i j h]
  change actualPortNativePauliCoefficient432 ((U (z,i))⁻¹*(travel U z (square i j))⁻¹*(U (z,i))) a=_
  rw [show (U (z,i))⁻¹*(travel U z (square i j))⁻¹*(U (z,i))=
    (U (z,i))⁻¹*(travel U z (square i j))⁻¹*((U (z,i))⁻¹)⁻¹ from by simp,
    actualPortNativePauliCoefficientConj432]
  simp only [inv_inv,actualPortNativePauliCoefficientInverse432,actualPortFineBaseStrength432,mul_neg,Finset.sum_neg_distrib]

theorem actualPortPhysicalReflectedStrengthSecondShift432 {N:Side}(U:Bkg (More N))(x:Site N)
    (i j:Axis)(h:i≠j)(a:Fin 3):
    let y:=node (YM.CF.Fixed.partnerSite N j x)
    let z:=y-step j
    actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 (YM.CF.Fixed.reflConfig N j U)) x i j a =
      -∑b:Fin 3,actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 (U (z,j))⁻¹) a b *
        actualPortFineBaseStrength432 U z i j b:=by
  intro y z
  rw [actualPortPhysicalReflectedStrengthPath432]
  unfold actualPortPhysicalSignedStrength432
  change actualPortNativePauliCoefficient432 (travel U y ((square i j).map (·.rotate (Signed.mirror j)))) a=_
  rw [actualPortSignedMirrorSquareSecond432 U y i j h]
  change actualPortNativePauliCoefficient432 ((U (z,j))⁻¹*(travel U z (square i j))⁻¹*(U (z,j))) a=_
  rw [show (U (z,j))⁻¹*(travel U z (square i j))⁻¹*(U (z,j))=
    (U (z,j))⁻¹*(travel U z (square i j))⁻¹*((U (z,j))⁻¹)⁻¹ from by simp,
    actualPortNativePauliCoefficientConj432]
  simp only [inv_inv,actualPortNativePauliCoefficientInverse432,actualPortFineBaseStrength432,mul_neg,Finset.sum_neg_distrib]

theorem actualPortPhysicalReflectedStrengthSpatial432 {N:Side}(U:Bkg (More N))(x:Site N)
    (i j t:Axis)(hi:t≠i)(hj:t≠j)(a:Fin 3):
    actualPortTargetStrengthLight432 (actualPortNativeGaugeField432 (YM.CF.Fixed.reflConfig N t U)) x i j a =
      actualPortFineBaseStrength432 U (node (YM.CF.Fixed.partnerSite N t x)) i j a:=by
  rw [actualPortPhysicalReflectedStrengthPath432]
  unfold actualPortPhysicalSignedStrength432
  rw [actualPortSignedMirrorSquareSpatial432 U _ i j t hi hj]
  rfl
end
end Paper
#print axioms Paper.actualPortPhysicalReflectedStrengthFirstShift432
#print axioms Paper.actualPortPhysicalReflectedStrengthSecondShift432
#print axioms Paper.actualPortPhysicalReflectedStrengthSpatial432
