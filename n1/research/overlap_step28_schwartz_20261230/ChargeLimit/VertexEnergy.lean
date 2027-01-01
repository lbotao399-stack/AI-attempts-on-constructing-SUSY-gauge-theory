import ChargeLimit.VertexBound
import ChargeLimit.VertexReduction
import ChargeLimit.JointMass
import ChargeLimit.CubicSize
import ChargeLimit.ResponseForms
import ChargeLimit.TraceSplit

/-! The minimizing linear lift converts the uniform trace bound to a coarse quadratic estimate. -/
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

open LogDet (speed)
variable {M : ℝ}

open Chart.Bounds.Modulus (budget budget_pos opt_bound kinetic_pos)
open Chart.Coordinates (total_nonneg total_norm total_smul)
open Fluctuation (gaugeForm response shell)

lemma effective_bound (A : Tree.Links N) :
    |Tree.effective A| ≤ 2 * L.C * budget L * Forest.mass A := by
  let X := Chart.encode (Forest.optimum N A)
  have hu : diag (action c 0) 0 X ≤ L.C * Chart.sq X := by
    unfold diag
    linarith only [L.upper L.zero_le L.origin X X,
      le_abs_self (hessian (action c 0) 0 X X)]
  rw [← Forest.optimum_energy,abs_of_nonneg (kinetic_pos _)]
  rw [Chart.Bounds.flat L.valid,show Chart.links X = Forest.optimum N A from rfl] at hu
  have he : Chart.sq X ≤ budget L * Forest.mass A := opt_bound L A
  linarith only [hu,mul_le_mul_of_nonneg_left he L.C_pos.le]

lemma shell_bound (h : Bound M) (hm : 0 < M) (A : Tree.Links N) :
    |shell (Tree.lift A)| ≤ scale L M * budget L / 4 * Forest.mass A := by
  rw [reduction L.valid,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have he := (trace_bound L h hm _).trans
    (mul_le_mul_of_nonneg_left (opt_bound L A) (scale_pos L hm).le)
  linarith only [he]

end ChargeLimit.FreeHessian
