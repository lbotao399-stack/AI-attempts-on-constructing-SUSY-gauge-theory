import ChargeLimit.ChartLine
import ChargeLimit.ChartCount

/-! Exact active-square sum and first variation in ordered Pauli coordinates. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

variable {X : Field N}

def action (c : SU2 → ℝ) (s : ℝ) (X : Field N) :=
  ∑ p ∈ faces N, atom c (window p s X)

def Ready (c : SU2 → ℝ) (s : ℝ) (X : Field N) :=
  ∀ p ∈ faces N, ContDiffAt ℝ 2 (atom c) (window p s X)

lemma classical (c : SU2 → ℝ) (X : Field N) :
    action c 0 X = Tree.wilson (field X) := by
  simp only [action,atom,window,trace,loop_eq,Tree.wilson,Force.action,Force.energy,
    zero_mul,sub_zero,Finset.mul_sum]

lemma affine (p : Face N) (s : ℝ) (X Y : Field N) (t : ℝ) :
    window p s (line X Y t) = line (window p s X) (here p Y) t := by
  apply Prod.ext
  · change s = s + t • (0:ℝ)
    simp
  rfl

lemma smooth_window (p : Face N) (s : ℝ) : ContDiff ℝ 2 (window p s) := by
  refine contDiff_const.prodMk (contDiff_pi.mpr fun i => contDiff_pi.mpr fun a => ?_)
  exact contDiff_apply ℝ ℝ (slot p i,a)

lemma Ready.eventually (h : Ready c s X) : ∀ᶠ Z in 𝓝 X, Ready c s Z := by
  unfold Ready
  exact (eventually_all_finset _).mpr fun p hp =>
    ((smooth_window p s).continuous.tendsto X).eventually ((h p hp).eventually (by norm_num))

lemma Ready.smooth (h : Ready c s X) : ContDiffAt ℝ 2 (action c s) X :=
  ContDiffAt.sum (f:=fun p Y => atom c (window p s Y)) fun p hp =>
    (h p hp).comp X (smooth_window p s).contDiffAt

lemma Ready.first (h : Ready c s X) (Y : Field N) :
    fderiv ℝ (action c s) X Y =
      ∑ p ∈ faces N, fderiv ℝ (atom c) (window p s X) (here p Y) := by
  have h1 := Chart.first (f:=action c s) (u:=Y) (x:=X) (t:=0) (by rw [start]; exact h.smooth)
  rw [start] at h1
  apply h1.unique
  unfold action
  apply HasDerivAt.fun_sum
  intro p hp
  have h2 := Chart.first (f:=atom c) (u:=here p Y) (x:=window p s X) (t:=0)
    (by rw [start]; exact h p hp)
  rw [start] at h2
  simpa only [affine] using h2

end ChargeLimit.Chart
