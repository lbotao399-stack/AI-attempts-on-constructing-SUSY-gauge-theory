import LatticeGap.Checks.Tube

/-! A single bounded Euclidean observation window at each word length. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
abbrev Points (k : ℕ) := Fin k → E4
abbrev Kernel (k : ℕ) := (Fin k → Fin 4 → ℂ) → ℂ

def anchor (k : ℕ) : Points k :=
  fun j => EuclideanSpace.single 0 (j.val : ℝ)

def cells (k : ℕ) : Set (Points k) :=
  Metric.ball (anchor k) (1 / 4)

theorem anchor_mem (k : ℕ) : anchor k ∈ cells k :=
  Metric.mem_ball_self (by norm_num)

theorem centers_exist (k : ℕ) :
    ∃ D ⊆ cells k, D.Countable ∧ cells k ⊆ closure D := by
  obtain ⟨A,c,d⟩ := TopologicalSpace.exists_countable_dense (↥(cells k))
  exact ⟨(↑) '' A, Subtype.coe_image_subset _ _, c.image _, fun x hx => closure_subtype.mp (d ⟨x,hx⟩)⟩

/-- The same countable centers work for every theory and every label list. -/
def centers (k : ℕ) : Set (Points k) := Classical.choose (centers_exist k)

theorem centers_spec (k : ℕ) :
    centers k ⊆ cells k ∧ (centers k).Countable ∧ cells k ⊆ closure (centers k) :=
  Classical.choose_spec (centers_exist k)

theorem inside_cell {x : Points k} (hx : x ∈ cells k) (j : Fin k)
    {y : E4} (hy : dist y (x j) ≤ 1 / 4) :
    |y 0 - (j.val : ℝ)| < 1 / 2 := by
  have e : dist (x j) (anchor k j) < 1 / 4 :=
    (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1/4)).mp hx j
  have d : dist y (anchor k j) < 1 / 2 := by linarith [dist_triangle y (x j) (anchor k j)]
  rw [dist_eq_norm] at d
  have b : |y 0 - (anchor k j) 0| ≤ ‖y - anchor k j‖ :=
    PiLp.norm_apply_le (y - anchor k j) 0
  simpa [anchor] using b.trans_lt d

theorem cells_order {x : Points k} (hx : x ∈ cells k) (i j : Fin k) (hij : i < j)
    {u v : E4} (hu : dist u (x i) ≤ 1/4) (hv : dist v (x j) ≤ 1/4) :
    u 0 < v 0 := by
  have e : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  linarith [(abs_lt.mp (inside_cell hx i hu)).2, (abs_lt.mp (inside_cell hx j hv)).1]

theorem cells_tube {x : Points k} (hx : x ∈ cells k) : euclid x ∈ tube k :=
  euclid_mem (fun i j h => cells_order hx i j h (by simp) (by simp))

#print axioms StressReadings.Points
#print axioms StressReadings.Kernel
#print axioms StressReadings.anchor
#print axioms StressReadings.cells
#print axioms StressReadings.anchor_mem
#print axioms StressReadings.centers_exist
#print axioms StressReadings.centers
#print axioms StressReadings.centers_spec
#print axioms StressReadings.inside_cell
#print axioms StressReadings.cells_order
#print axioms StressReadings.cells_tube

end StressReadings
