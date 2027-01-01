import ChargeLimit.GasTile
import ChargeLimit.ShellRows

/-! Embedding the free fluctuations, and summing the translated second variations in those coordinates. -/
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

open Asymptotic (Phase form)

lemma extend_mass (u : U N) : Chart.sq (extend N u) = Asymptotic.size u := by
  have he : Chart.Free (fun i => (extend N u i)^2) := by
    intro i hi
    change (extend N u i)^2 = 0
    rw [free u i hi]
    norm_num
  rw [Chart.sq,← restrict_sum _ he]
  simp only [at_idx,Fintype.sum_prod_type,Asymptotic.size]

lemma extend_le (u : U N) : ‖extend N u‖ ≤ ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  by_cases hi : i.1 ∈ range (TreeHaar.reserved N)
  · rw [free _ i hi,norm_zero]; exact norm_nonneg _
  obtain ⟨j,rfl⟩ := complete i hi
  rw [at_idx]
  exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)

lemma grab_le (p : Face N) (u : U N) : ‖grab p u‖ ≤ ‖u‖ :=
  (Chart.read_le p (extend N u)).trans (extend_le u)

lemma grab_mass (u : U N) : (∑ p ∈ faces N, ‖grab p u‖^2) ≤ 6 * Asymptotic.size u := by
  rw [← extend_mass]
  exact incidence (extend N u)

lemma form_sum (X : Chart.Field N) (u : U N) :
    form (shifted X) u = ∑ p ∈ faces N, diag (tile (readL p X)) 0 (grab p u) := by
  have h1 := Chart.second (f:=Asymptotic.cost (shifted X)) (u:=u) (x:=0) (t:=0)
    (smooth X).contDiffAt u
  rw [Chart.start] at h1
  apply h1.unique
  simp_rw [first_sum,along,map_zero]
  apply HasDerivAt.fun_sum
  intro p _
  have h2 := Chart.second (f:=tile (readL p X)) (u:=grab p u) (x:=0) (t:=0)
    (tile_smooth _).contDiffAt (grab p u)
  rw [Chart.start] at h2
  exact h2

end ChargeLimit.FreeHessian
