import ChargeLimit.GLPoint
import ChargeLimit.GLMajor

/-! Physical and rescaled integrands with separate massless and massive finite parts. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

def raw (i j : Fin 4) (L : ℝ) (x : Space) :=
  Screening.quad (total i j 1 (1/L) x)

def hard (P : Base → ℝ) (x : Space) :=
  gap P ‖x‖ 0 (unitDir x) / ‖x‖^4

def approx (P : Base → ℝ) (L : ℝ) (x : Space) :=
  gap P (radius L x) (rel L x) (ray L x) / (radius L x)^4

def cap (P : Base → ℝ) (x : Space) :=
  P (0,rel 1 x,ray 1 x) / (radius 1 x)^4

def tailTerm (i j : Fin 4) (x : Space) :=
  if 1 ≤ ‖x‖ then density i j x else 0

def soft (i j : Fin 4) (x : Space) := cap (profile i j) x - tailTerm i j x

def edge (i j : Fin 4) (x : Space) :=
  if 1 < ‖x‖ then density i j x else 0

lemma raw_eq (i j : Fin 4) (hL : 0 < L) (x : Space) :
    raw i j L x = profile i j (point L x) / (radius L x)^4 := by
  have he := raw_entry (rad_pos hL x).ne' i j (rel L x) (ray L x)
  rw [ray_eq hL,rad_rel hL] at he
  exact he

lemma raw_split (i j : Fin 4) (hL : 0 < L) (x : Space) :
    raw i j L x = approx (profile i j) L x + L^4 * cap (profile i j) (L • x) := by
  rw [raw_eq i j hL,cap,dilated_ray hL,dilated_rel hL,dilated_radius hL,point,approx,gap]
  have ht := rad_pos hL x
  field_simp
  ring

end ChargeLimit.VectorLoop
