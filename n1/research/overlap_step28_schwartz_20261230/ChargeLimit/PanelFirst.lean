import ChargeLimit.PanelCompact

/-! Control of each first derivative along a full line segment. -/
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

lemma within (hx : ‖X‖ ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) : ‖t • X‖ ≤ 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx

lemma within_box (hx : ‖X‖ ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) (p : Face N) :
    ‖line 0 (readL p X) t‖ ≤ 1 := by
  rw [line,zero_add,← map_smul]
  exact (Chart.read_le (N:=N) p (t • X)).trans (within hx ht)

lemma move_first (h : Uniform M) (hx : ‖X‖ ≤ 1) (ht : t ∈ Icc (0:ℝ) 1)
    (p : Face N) (i j : I N) : |firstTerm X p i j t| ≤ M * ‖readL p X‖ := by
  have he := h i j p _ (within_box hx ht p)
  unfold weight at he
  have hd := (le_add_of_nonneg_right (norm_nonneg (hessian (localH (probe i p) (probe j p))
    (line 0 (readL p X) t)))).trans he
  rw [firstTerm,← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

lemma move_absent (h : i ∉ touched p ∨ j ∉ touched p) (X : Chart.Field N) (t : ℝ) :
    firstTerm X p i j t = 0 := by
  simp [firstTerm,absent h]

end ChargeLimit.FreeHessian
