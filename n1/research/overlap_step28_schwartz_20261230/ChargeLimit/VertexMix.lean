import ChargeLimit.VertexPolar
import ChargeLimit.VertexPower

/-! Optimal polarization by rebalancing the two energies. The zero directions are included. -/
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

lemma polar {D : Tree.Links N →L[ℝ] Tree.Links N →L[ℝ] ℝ}
    (hs : ∀ A B, D A B = D B A) (hd : ∀ A, |D A A| ≤ M * Forest.mass A) :
    Mix D M := by
  intro A B
  have pos (Y : Tree.Links N) (hy : Y ≠ 0) : 0 < Real.sqrt (Forest.mass Y) := by
    exact Real.sqrt_pos.2 ((sq_pos_of_pos (norm_pos_iff.mpr hy)).trans_le (total_norm Y))
  have hz : Forest.mass (0:Tree.Links N) = 0 := by
    simpa using total_smul A 0
  by_cases ha : A = 0
  · simp [ha,hz]
  by_cases hb : B = 0
  · simp [hb,hz]
  have h := polar_sum hs hd ((Real.sqrt (Forest.mass B)) • A) ((Real.sqrt (Forest.mass A)) • B)
  simp only [total_smul,map_smul,smul_apply,smul_eq_mul,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt (Forest.mass B) * Real.sqrt (Forest.mass A)
    from mul_pos (mul_pos (by norm_num) (pos B hb)) (pos A ha))
  apply le_trans (le_trans (le_of_eq (by ring : _ = 2 * (Real.sqrt (Forest.mass A) *
    (Real.sqrt (Forest.mass B) * |D A B|)))) h)
  have h1 := Real.sq_sqrt (total_nonneg A)
  have h2 := Real.sq_sqrt (total_nonneg B)
  apply le_of_eq
  linear_combination -M * (Real.sqrt (Forest.mass B))^2 * h1 -
    M * (Real.sqrt (Forest.mass A))^2 * h2

/-- One constant for the gauge-loop operator on all coarse periods. -/
theorem gauge_bound (hc : IsCutoff c) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ+, Mix (gaugeForm c N) C := by
  obtain ⟨D⟩ := Chart.bounds hc
  obtain ⟨K⟩ := Force.collar hc
  obtain ⟨M,hm,h⟩ := uniform
  exact ⟨power D K M,power_pos D K hm,fun _ =>
    polar (fun A B => (Fluctuation.symmetric hc A B).1) (diagonal_bound D K h hm)⟩

end ChargeLimit.FreeHessian
