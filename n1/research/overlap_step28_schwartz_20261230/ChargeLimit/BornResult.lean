import ChargeLimit.BornReading
import ChargeLimit.FreeBump
import ChargeLimit.CubeCenter

/-! Exact smeared values for both free columns at every compact
nonnegative reflected probe, in particular the explicit unit bump. -/
noncomputable section
open Paper Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube Tubes
variable {g : Test} {F : Field} {G : Space → Mat} {p : Space × Space}
variable {k l α b μ : Fin 4}

def S (k l : Fin 4) : Field := fun μ x =>
  curvature x k l * gamma μ * spinLine x

def T (k l : Fin 4) : Field := fun μ x =>
  gamma μ * curvature x k l * spinLine x

lemma slash_zero : slash 0 = 0 := by
  simp [slash,coord]

lemma S_eq (h : k ≠ l) :
    S k l = fun μ x => (4:ℂ) • first (gamma k * gamma l) μ x := by
  funext μ x
  by_cases hx : x = 0
  · subst x
    simp [S,spinLine,slash_zero,first,axial,Q,rightLine]
  exact expand_S hx h μ

lemma T_eq (h : k ≠ l) :
    T k l = fun μ x => (4:ℂ) • second (gamma k * gamma l) μ x := by
  funext μ x
  by_cases hx : x = 0
  · subst x
    simp [T,spinLine,slash_zero,second]
  exact expand_T hx h μ

theorem test_scale (F : Field) (z : ℂ) (α b : Fin 4) (g : Test) :
    tested (fun μ x => z • F μ x) α b g = z * tested F α b g := by
  rw [tested,tested,Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smear,smear,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  exact mul_left_comm _ _ _

theorem S_zero (hg : Free.Probe g) (h : k ≠ l) (α b : Fin 4) :
    tested (S k l) α b g = 0 := by
  rw [S_eq h,test_scale,tested_first hg h,mul_zero]

theorem T_test (hg : Free.Probe g) (h : k ≠ l) (α b : Fin 4) :
    tested (T k l) α b g = (16:ℂ) * (gamma k * gamma l) α b * (size g:ℂ) := by
  rw [T_eq h,test_scale,tested_second hg]
  ring

theorem reference (hg : Free.Probe g) :
    tested (S 0 1) 0 0 g = 0 ∧
    tested (T 0 1) 0 0 g = (16:ℂ) * Complex.I * (size g:ℂ) ∧
    tested (T 0 1) 0 0 g ≠ 0 := by
  rw [S_zero hg (by decide),T_test hg (by decide),east_eq,diagonal_apply_eq]
  rw [show east 0 = Complex.I from rfl]
  refine ⟨rfl,rfl,mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_⟩
  exact Complex.ofReal_ne_zero.mpr (size_pos hg).ne'

theorem explicit : tested (T 0 1) 0 0 Free.sample ≠ 0 :=
  (reference Free.sample_probe).2.2

end ChargeLimit.Born
