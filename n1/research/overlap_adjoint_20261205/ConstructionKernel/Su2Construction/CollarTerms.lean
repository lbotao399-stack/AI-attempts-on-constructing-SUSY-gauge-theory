import Su2Construction.Hits

/-! The derivative of the actual plaquette product. Each occurrence of the
convolved bump is kept, with a zero derivative at a closed bump endpoint. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Measured

def bumpHit (A : Mat2) (d : ℝ) : ℝ :=
  let x := 1 - (240:ℝ)^2 * (2 - traceReal A)
  if 0 < x then (x⁻¹)^2 * cutoffBump A * ((240:ℝ)^2 * d) else 0

variable {n : ℕ} [NeZero n] (R : LinkRotation n) (β : ℝ)

def collarHit (u : Config n → Mat2) (U : Config n) : ℝ :=
  ∫ v : SU2, cutoffBump (fundamental v) *
    bumpHit (star (u U) * fundamental v)
      (velocity R.flow (fun V => traceReal (star (u V) * fundamental v)) U) ∂gaugeHaar

def weightHit (u : Config n → Mat2) (U : Config n) : ℝ :=
  Real.exp (β/2 * traceReal (u U)) * (β/2 * velocity R.flow (fun V => traceReal (u V)) U)
      * collar (u U) +
    Real.exp (β/2 * traceReal (u U)) * collarHit R u U

def faceWeight (U : Config n) (x : Site n) (μ ν : Fin 4) : ℝ :=
  if μ < ν then plaquetteWeight β (plaquette U x μ ν) else 1

def faceHit (U : Config n) (x : Site n) (μ ν : Fin 4) : ℝ :=
  if μ < ν then weightHit R β (fun V => plaquette V x μ ν) U else 0

def densityHit (U : Config n) : ℝ :=
  productHit (fun x => ∏ μ, ∏ ν, faceWeight β U x μ ν)
    (fun x => productHit (fun μ => ∏ ν, faceWeight β U x μ ν)
      (fun μ => productHit (faceWeight β U x μ) (faceHit R β U x μ)))

end XuGap.Su2Construction
end
