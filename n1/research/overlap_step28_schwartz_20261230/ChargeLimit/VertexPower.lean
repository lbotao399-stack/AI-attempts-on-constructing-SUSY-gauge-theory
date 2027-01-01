import ChargeLimit.VertexEnergy

/-! Uniform bounds include the cutoff shift, with the same single power of coarse mass. -/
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

def power (L : Bounds c) (K : Force.Collar c) (M : ℝ) :=
  2 * (scale L M * budget L / 4 + |Tree.shift K| * (2 * L.C * budget L) / 8)

lemma power_pos (K : Force.Collar c) (hm : 0 < M) : 0 < power L K M := by
  have := L.C_pos
  have hb := budget_pos (L:=L)
  have hs := scale_pos L hm
  unfold power
  positivity

theorem diagonal_bound (K : Force.Collar c) (h : Bound M) (hm : 0 < M)
    (A : Tree.Links N) : |gaugeForm c N A A| ≤ power L K M * Forest.mass A := by
  have hd := (Fluctuation.diagonal L.valid A).1
  rw [Fluctuation.split_response K (Fluctuation.lifted_path A) (Tree.lifted A)] at hd
  have hs := abs_add_le (shell (Tree.lift A)) (Fluctuation.localShift K A)
  rw [← hd,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),Fluctuation.localShift,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<8),abs_mul] at hs
  unfold power
  linarith only [hs,shell_bound L h hm A,
    mul_le_mul_of_nonneg_left (effective_bound L A) (abs_nonneg (Tree.shift K))]

end ChargeLimit.FreeHessian
