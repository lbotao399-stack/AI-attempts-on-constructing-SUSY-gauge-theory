import ChargeLimit.APAmplitudes
import ChargeLimit.APBilinear

/-! The combined same-hop term is exactly independent of the direction of propagation. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker
open Dispersion (mass sine symbol energy)
variable {z w : Phase}

lemma hit_add (cut : Lattice N) (i : Fin 4) (P Q : FieldOp N) :
    hit cut i (P+Q) = hit cut i P + hit cut i Q := by
  simp only [hit,step,Matrix.add_mul,star_add,smul_add,smul_sub,Matrix.mul_add,Matrix.mul_sub]
  abel

def sea (cut : Lattice N) (i : Fin 4) (p : Lattice N) :=
  oneHop (frequency p) (slice cut (hit cut i (dye (fun _ => (1/2:ℂ)) (L*L))) p p)

lemma seagull (cut : Lattice N) (i j : Fin 4) (p : Lattice N) :
    oneHop (frequency p) (slice cut (hit cut i (second (shape cut j false))) p p) +
    oneHop (frequency p) (slice cut (hit cut i (second (shape cut j true))) p p) =
      sea cut i p := by
  rw [← oneHop_add,← s_add,← hit_add,common]
  rfl

end ChargeLimit.Screening
