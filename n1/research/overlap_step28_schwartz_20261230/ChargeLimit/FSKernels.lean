import ChargeLimit.FSVariation

/-! External momentum differences on the exact half-integer lattice, separated at the actual and zero radius. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}

def angular (i j : Fin 4) (r : ℝ) (u : Space) :=
  curvature i j r u - curvature i i r u

def wave (i j : Fin 4) (r : ℝ) (x : Space) :=
  Screening.even (curve i j r (unitDir x)) ‖x‖⁻¹

def lattice (i j : Fin 4) (r : ℝ) (x : Space) :=
  (‖x‖⁻¹)^2 * (wave i j r x - wave i i r x)

def correction (i j : Fin 4) (r : ℝ) (x : Space) :=
  (‖x‖⁻¹)^4 * (angular i j r (unitDir x) - angular i j 0 (unitDir x))

def discrete (i j : Fin 4) (r : ℝ) (x : Space) :=
  lattice i j r x - correction i j r x

lemma angular_eq (e : i ≠ j) (hu : ‖u‖ = 1) : angular i j 0 u = lead i j u := by
  rw [angular,curvature_zero hu,curvature_zero hu,Infrared.angular e hu]

lemma lattice_eq (k : Lattice N) (i j : Fin 4) :
    lattice i j (rad k) (index k) =
      mesh N^2 * Screening.value i j (momentum k) (mesh N) := by
  change ratio k ^ 2 * (Screening.even (curve i j (rad k) (omega k)) (ratio k) -
    Screening.even (curve i i (rad k) (omega k)) (ratio k)) = _
  rw [Infrared.centered,Infrared.centered,Screening.value,← Infrared.multiply k]
  ring

lemma lattice_split (k : Lattice N) (e : i ≠ j) :
    discrete i j (rad k) (index k) - lead i j (index k) =
      ratio k^2 * ((wave i j (rad k) (index k) - curvature i j (rad k) (omega k)*ratio k^2) -
        (wave i i (rad k) (index k) - curvature i i (rad k) (omega k)*ratio k^2)) := by
  rw [discrete,lattice,correction,Infrared.factor,← angular_eq e (Infrared.omega_unit k)]
  simp only [angular,omega,ratio,unitDir]
  ring

end ChargeLimit.FiniteScreen
