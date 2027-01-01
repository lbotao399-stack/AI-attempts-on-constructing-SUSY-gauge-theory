import ChargeLimit.AsymGaussian

/-! A genuine global cost gap with analytic input required only at one group point. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

def cost (A : Links E → ℝ) (u : Space E) := A (put u)
def increment (A : Links E → ℝ) (x : Links E) := A x - A 1
def form (A : Links E → ℝ) (u : Space E) := diag (cost A) 0 u

structure Phase (A : Links E → ℝ) where
  cont : Continuous A
  smooth : ContDiffAt ℝ 2 (cost A) 0
  K : ℝ
  pos : 0 < K
  gap : ∀ x : Links E, Gibbs.distSq x 1 ≤ K * increment A x

namespace Phase
variable (P : Phase A)

include P in
lemma nonnegative (x : Links E) : 0 ≤ increment A x :=
  nonneg_of_mul_nonneg_right ((Gibbs.dist_nonneg _ _).trans (P.gap x)) P.pos

include P in
lemma zero : fderiv ℝ (cost A) 0 = 0 := by
  have hm : IsLocalMin (cost A) 0 := by
    refine Eventually.of_forall fun u => ?_
    change cost A 0 ≤ cost A u
    rw [cost,cost,LocalHaar.put_zero]
    exact sub_nonneg.mp (P.nonnegative _)
  exact hm.hasFDerivAt_eq_zero (P.smooth.differentiableAt (by norm_num)).hasFDerivAt

include P in
theorem quadratic (u : Space E) :
    Tendsto (fun t : ℝ => increment A (put (t • u)) / t^2) (𝓝[≠] 0) (𝓝 (form A u/2)) := by
  have hh : ContDiffAt ℝ 2 (cost A) (Chart.line 0 u 0) := by rw [Chart.start]; exact P.smooth
  have hd := Chart.first (x:=0) (u:=u) (t:=0) hh
  rw [Chart.start,P.zero] at hd
  have hv := Thermal.Vacuum.quadratic (f:=fun t => cost A (Chart.line 0 u t))
    (hh.comp 0 (Chart.smooth_line (0:Space E) u).contDiffAt) hd
  rw [Chart.along P.smooth] at hv
  simpa only [Chart.line,zero_add,zero_smul,cost,LocalHaar.put_zero,form,increment] using hv

end Phase

end ChargeLimit.Asymptotic
