import ChargeLimit.VertexSign
import ChargeLimit.VertexSmooth

/-! Simultaneous conjugation on the background and on the actual Gaussian axes. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

def flip (a : Fin 3) (X : Chart.Field N) : Chart.Field N := fun i => parity a i.2 * X i

def swap (a : Fin 3) : U N →ₗ[ℝ] U N where
  toFun u i := signs a (u i)
  map_add' u v := by funext i b; simp [signs,mul_add]
  map_smul' t u := by funext i b; simp [signs,mul_left_comm]

lemma commute (a : Fin 3) (u : U N) : extend N (swap a u) = flip a (extend N u) := by
  funext j
  by_cases he : j.1 ∈ range (TreeHaar.reserved N)
  · rw [flip,free _ _ he,free _ _ he,mul_zero]
  obtain ⟨k,rfl⟩ := complete j he
  rw [flip,at_idx,at_idx]
  rfl

lemma flip_link (a : Fin 3) (X : Chart.Field N) (e : Edge (N*2)) :
    Chart.field (flip a X) e = spin a (Chart.field X e) :=
  (spin_link a (fun b => X (e,b))).symm

lemma invariant (a : Fin 3) (X : Chart.Field N) (u : U N) :
    Asymptotic.cost (shifted (flip a X)) (swap a u) = Asymptotic.cost (shifted X) u := by
  have hh : Chart.field (flip a X) * Chart.field (flip a (extend N u)) =
      Thermal.Model.rotate (Thermal.Model.quarter a)⁻¹ (Chart.field X * Chart.field (extend N u)) := by
    funext e
    rw [Pi.mul_apply,flip_link,flip_link,← spin_mul]
    simp only [Thermal.Model.rotate,gaugeTransform,Pi.mul_apply,inv_inv,spin]
  rw [Asymptotic.cost,Asymptotic.cost,shifted,shifted,← field,← field,commute,hh,
    Thermal.Model.action_rotate]

end ChargeLimit.FreeHessian
