import ChargeLimit.LoopSum
import ChargeLimit.VertexMix

/-! A single bilinear form for the fine gauge correction, including all cutoff faces. -/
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

open TraceBound (rows cols)

variable {P : ℝ}

open Chart.Coordinates (classical data)
open Fluctuation (gaugeLoop gaugeForm)

def quad (c : SU2 → ℝ) (N : ℕ+) :
    Chart.Field N →ₗ[ℝ] Chart.Field N →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y : Chart.Field N =>
    hessian potential 0 X Y / 4 + (∑ p ∈ faces N,
      hessian (localCut c) 0 (readL p X) (readL p Y)) / 2)
    (by intros; simp only [map_add,add_apply,Finset.sum_add_distrib]; ring)
    (by intros; simp only [map_smul,smul_apply,smul_eq_mul,← Finset.mul_sum]; ring)
    (by intros; simp only [map_add,Finset.sum_add_distrib]; ring)
    (by intros; simp only [map_smul,smul_eq_mul,← Finset.mul_sum]; ring)

lemma quad_diag (c : SU2 → ℝ) (X : Chart.Field N) :
    quad c N X X = diag potential 0 X / 4 + cutDiag c X / 2 := rfl

def jointCost (c : SU2 → ℝ) (X : Chart.Field N) := potential X / 2 + Chart.Bounds.slope c X

theorem quad_bound (hc : IsCutoff c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+} (X : Chart.Field N), |quad c N X X| ≤ C * Chart.sq X := by
  obtain ⟨D⟩ := Chart.bounds hc
  obtain ⟨M,hm,h⟩ := uniform
  refine ⟨scale D M / 4 + ‖hessian (localCut c) 0‖ * 3,by have := scale_pos D hm; positivity,?_⟩
  intro N X
  rw [quad_diag,ray_log hc,trace_as_matrix]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [trace_bound D h hm X,cut_bound c X]

end ChargeLimit.FreeHessian
