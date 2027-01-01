import ChargeLimit.ProbeDerivative
import ChargeLimit.CloverSmooth

/-! The four oriented loops give a twice differentiable ambient complex mark. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

open Matrix
open Clover (read square color loop ori)

lemma read_smooth (x : Lattice N) (i : Fin 4) (s : Bool) :
    ContDiff ℝ 2 (read x i s) := by
  cases s
  · exact contDiff_apply _ _ _
  exact (starL' ℝ).contDiff.comp (contDiff_apply _ _ _)

lemma square_smooth (x : Lattice N) (i j : Fin 4) (s t : Bool) :
    ContDiff ℝ 2 (square x i j s t) :=
  ((read_smooth _ _ _).mul (read_smooth _ _ _)).mul
    ((starL' ℝ).contDiff.comp ((read_smooth _ _ _).mul (read_smooth _ _ _)))

def scalar (a : Fin 3) (X : Tree.Mat) := trace (pauli a * X) / (2*Complex.I)

lemma scalar_smooth (a : Fin 3) : ContDiff ℝ 2 (scalar a) :=
  ((traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.contDiff.comp
    (contDiff_const.mul contDiff_id)).div_const _

def clover (x : Lattice N) (i j : Fin 4) (a : Fin 3) (X : Fields N) :=
  (1/4:ℂ) * ∑ s, ∑ t, ori s * ori t * scalar a (square (fineSite x) i j s t X)

lemma clover_smooth (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    ContDiff ℝ 2 (clover x i j a) :=
  contDiff_const.mul (ContDiff.sum fun _ _ => ContDiff.sum fun _ _ =>
    contDiff_const.mul ((scalar_smooth a).comp (square_smooth _ _ _ _ _)))

lemma clover_eq (x : Lattice N) (i j : Fin 4) (a : Fin 3) (U : GaugeField (N*2)) :
    clover x i j a (point U) = Clover.strength U x i j a := by
  simp only [clover,scalar,Clover.strength,Clover.curvature,color,Clover.square_loop]
  rfl

end Model

end ChargeLimit.Thermal
