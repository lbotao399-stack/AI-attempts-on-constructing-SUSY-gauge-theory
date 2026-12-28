import SmearRows
import LocalBounds.FrameSite

/-!
# The complete two-form on the displacement

Contract the second undotted slot first. The diagonal entries of the
alternating term vanish. The signed off-diagonal entries give precisely
the two coefficients in the rotated real-smear primitive.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4900

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} (M : PointMultiplet S V τ)

theorem alternating_row (z : Z) (i : Fin 2) (B : V) :
    spinEval (components (bar z)) (fun k => if i = k then 0 else if i = 1 then B else -B) =
      plusWeight z i • B := by
  fin_cases i <;> simp [spinEval,components,bar,plusWeight]

theorem curl_row (z p : Z) (B : V) (i : Fin 2) (y : Z) :
    spinEval (components (bar z)) (fun k =>
      M.curlPart (components z) (components p) B i k (components y)) =
      det y p • plusWeight z i • B +
      det z y • spinEval (components (bar z)) (fun k => M.mixedAt (components z) i k) := by
  rw [← alternating_row]
  simp only [PointMultiplet.curlPart,spinEval,det]
  fin_cases i <;> simp [components,bar] <;> module

theorem smear_curl_row (f : τ) (z p : Z) (B : V) (i : Fin 2) (y : Z) :
    M.smear f false (spinEval (components y) (fun j =>
      spinEval (components (bar z)) (fun k =>
        M.curlPart (components z) (components p) B i k (spinUnit j)))) =
      rowPrimitive (M.fz f) z p (M.smear f false B) i y := by
  have h (k : Fin 2) : spinEval (components y) (fun j =>
      M.curlPart (components z) (components p) B i k (spinUnit j)) =
      M.curlPart (components z) (components p) B i k (components y) := by
    fin_cases i <;> fin_cases k <;>
      simp [spinEval,PointMultiplet.curlPart,spinUnit,Pi.single_apply] <;> module
  have c (A : Fin 2 → Fin 2 → V) :
      spinEval (components y) (fun j => spinEval (components (bar z)) (A j)) =
      spinEval (components (bar z)) (fun k => spinEval (components y) (fun j => A j k)) := by
    unfold spinEval
    module
  rw [c (fun j k => M.curlPart (components z) (components p) B i k (spinUnit j))]
  simp_rw [h]
  rw [curl_row,map_add,map_smul,map_smul,map_smul,mixed_smear]
  rfl

theorem primitive_smear (f : τ) (w : Momentum) (z p : Z) (B : V) :
    M.smear f false (M.movingPrimitive w (components (bar z)) (components p) B) =
      offsetPrimitive (M.fz f) z p (M.smear f false B) (coordinates w) := by
  rw [primitive_columns,pauli_rows,map_add]
  change M.smear f false (spinEval (components (firstRow (coordinates w))) (fun j =>
      spinEval (components (bar z)) (fun k =>
        M.curlPart (components z) (components p) B 0 k (spinUnit j)))) +
    M.smear f false (spinEval (components (secondRow (coordinates w))) (fun j =>
      spinEval (components (bar z)) (fun k =>
        M.curlPart (components z) (components p) B 1 k (spinUnit j)))) = _
  rw [smear_curl_row,smear_curl_row]
  rfl

#print axioms XuGap.EnergyUnits.alternating_row
#print axioms XuGap.EnergyUnits.curl_row
#print axioms XuGap.EnergyUnits.smear_curl_row
#print axioms XuGap.EnergyUnits.primitive_smear
end EnergyUnits
end XuGap
