import TargetVacuumContinuation.Recentering
import TargetVacuumContinuation.Cosine

/-! A bare-coupling strip. Magnetic nonvanishing at one real point suffices on this fixed grid. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

theorem vertical_bound (p : Bool) (N : ℕ+) (h : IsCutoff c) (z : ℂ) :
    ‖Z p N c z‖ ≤ if p then partitionP N c z.re else partitionA N c z.re := by
  have e : ‖Z p N c z‖ ≤ (Z p N c z.re).re := vertical _ _ (amplitude_nonneg p h) z
  rwa [real_value p N h,Complex.ofReal_re] at e

theorem axis_zero (p : Bool) (N : ℕ+) (h : IsCutoff c) (x y : ℝ) :
    Z p N c x = 0 ↔ Z p N c y = 0 :=
  (vanish (action_cont p).measurable (action_le p) (amplitude_integrable N p h)
    (amplitude_nonneg p h) x).trans
  (vanish (action_cont p).measurable (action_le p) (amplitude_integrable N p h)
    (amplitude_nonneg p h) y).symm

theorem magnetic_all (N : ℕ+) (h : IsCutoff c) {x : ℝ} (a : 0 < partitionP N c x) (y : ℝ) :
    0 < partitionP N c y := by
  refine (partitionP_nonneg N h y).lt_of_ne ?_
  intro hy
  have k := axis_zero true N h y x
  rw [flux N h,flux N h,← hy,Complex.ofReal_zero] at k
  exact a.ne' (Complex.ofReal_eq_zero.mp (k.mp rfl))

theorem strip (p : Bool) (N : ℕ+) (h : IsCutoff c) (z : ℂ)
    (t : |z.im| * width (N*2) < Real.pi / 2)
    (r : 0 < if p then partitionP N c z.re else partitionA N c z.re) :
    Z p N c z ≠ 0 := by
  have b : 0 < (reduced p N c z.re).re := by
    rw [real_reduced p N h,Complex.ofReal_re]
    exact mul_pos (Real.exp_pos _) r
  have j : 0 < (reduced p N c z).re := positive (centered_cont p).measurable
    (centered_le p) (amplitude_integrable N p h) (amplitude_nonneg p h) (width_pos _).le z t b
  rw [split p N h]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  intro e
  simp [e] at j

theorem anti_strip (N : ℕ+) (h : IsCutoff c) (z : ℂ)
    (t : |z.im| * width (N*2) < Real.pi / 2) : Z false N c z ≠ 0 :=
  strip false N h z t (partitionA_pos N h _)

theorem magnetic_strip (N : ℕ+) (h : IsCutoff c) {x : ℝ} (a : 0 < partitionP N c x)
    (z : ℂ) (t : |z.im| * width (N*2) < Real.pi / 2) : Z true N c z ≠ 0 :=
  strip true N h z t (magnetic_all N h a _)

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.vertical_bound
#print axioms TargetVacuumContinuation.axis_zero
#print axioms TargetVacuumContinuation.magnetic_all
#print axioms TargetVacuumContinuation.strip
#print axioms TargetVacuumContinuation.anti_strip
#print axioms TargetVacuumContinuation.magnetic_strip
