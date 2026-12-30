import StressReadings.Cells

/-! A fixed shrinking family of separated probes, with strict time ordering at every step. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {k : ℕ}
def width (m : ℕ) : ℝ := (1 / ((m : ℝ) + 1)) * (1/4)

theorem width_pos (m : ℕ) : 0 < width m := by unfold width; positivity

theorem width_le (m : ℕ) : width m ≤ 1/4 := by
  unfold width
  exact mul_le_of_le_one_left (by norm_num) ((div_le_one (by positivity)).mpr (by simp))

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  simpa only [zero_mul] using
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((1:ℝ)/4)

def bump (x : E4) (m : ℕ) : ContDiffBump x :=
  ⟨width m / 2, width m, half_pos (width_pos m), half_lt_self (width_pos m)⟩

theorem bump_cpt (x : E4) (m : ℕ) :
    HasCompactSupport fun y => ((bump x m y : ℝ) : ℂ) :=
  (bump x m).hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)

def test (x : E4) (m : ℕ) : Test :=
  (bump_cpt x m).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((bump x m).contDiff (n := ⊤)))

theorem test_val (x : E4) (m : ℕ) (y : E4) :
    test x m y = ((bump x m y : ℝ) : ℂ) := rfl

theorem test_support (x : E4) (m : ℕ) {y : E4} (hy : y ∈ tsupport (test x m)) :
    dist y x ≤ 1/4 := by
  have s : tsupport (test x m) ⊆ tsupport (bump x m) := by
    apply closure_mono
    intro z hz h
    exact hz (by rw [test_val, h, Complex.ofReal_zero])
  have t := s hy
  rw [(bump x m).tsupport_eq] at t
  exact (show dist y x ≤ width m from t).trans (width_le m)

def tests (x : Points k) (m : ℕ) : Fin k → Test := fun j => test (x j) m

theorem ordered {x : Points k} (hx : x ∈ cells k) (m : ℕ) : TimeOrdered (tests x m) :=
  ⟨fun j => bump_cpt (x j) m,
    fun i j h _ hu _ hv => cells_order hx i j h (test_support _ m hu) (test_support _ m hv)⟩

theorem product_eq (x : Points k) (m : ℕ) (y : Points k) :
    ∏ j, tests x m j (y j) = ((∏ j, bump (x j) m (y j) : ℝ) : ℂ) := by
  simp only [tests, test_val, Complex.ofReal_prod]

theorem product_dist {x y : Points k} {m : ℕ}
    (h : (∏ j, bump (x j) m (y j)) ≠ 0) : dist y x < width m := by
  refine (dist_pi_lt_iff (width_pos m)).mpr fun j => ?_
  have e : y j ∈ Function.support (bump (x j) m) :=
    (Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ j)
  rwa [(bump (x j) m).support_eq] at e

#print axioms StressReadings.width
#print axioms StressReadings.width_pos
#print axioms StressReadings.width_le
#print axioms StressReadings.width_zero
#print axioms StressReadings.bump
#print axioms StressReadings.bump_cpt
#print axioms StressReadings.test
#print axioms StressReadings.test_val
#print axioms StressReadings.test_support
#print axioms StressReadings.tests
#print axioms StressReadings.ordered
#print axioms StressReadings.product_eq
#print axioms StressReadings.product_dist

end StressReadings
