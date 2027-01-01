import ChargeLimit.SealExact

/-! Genuine C² regularity at the trivial field for the full cutoff integral and its logarithm. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
open Force (chord)
open Haar (Links law Edge)
open TreeHaar (fill Free)
variable {U : GaugeField (N*2)} {V : GaugeField N} {A : Tree.Links N}
  {G : Links (Free N)} {η : ℝ}

def single (c : SU2 → ℝ) (z : Chart.Box) := c (Chart.loop z)
def piece (c : SU2 → ℝ) (p : Face N) (X : Chart.Field N) := single c (read p X)

lemma piece_smooth (hc : IsCutoff c) (p : Face N) : ContDiff ℝ 2 (piece c p) :=
  (Chart.cutoff_smooth hc).comp (FreeHessian.readL p).toContinuousLinearMap.contDiff

theorem cutoff_smooth (hc : IsCutoff c) (N : ℕ+) : ContDiff ℝ 2 (cutoff (N:=N) c) :=
  contDiff_prod (f:=piece c) (t:=faces N) fun p _ => piece_smooth hc p

lemma physical (hx : ‖X‖ ≤ 1) (β : ℝ) : ContDiffAt ℝ 2 (energy β) X :=
  (contDiffAt_const.mul (ordinary X)).add (barrier_smooth hx)

lemma marked_smooth (hc : IsCutoff c) (hx : ‖X‖ ≤ 1) (β : ℝ) :
    ContDiffAt ℝ 2 (marked β c) X :=
  (physical hx β).neg.exp.mul (cutoff_smooth hc N).contDiffAt

lemma marked_valid (hc : IsCutoff c) (hr : r ≤ 1) (β : ℝ) (N : ℕ+) :
    Valid r 2 (marked β c) (0:Chart.Field N) := by
  intro u hu
  rw [zero_add]
  exact marked_smooth hc (in_cube hr hu) β

lemma confined_smooth (hc : IsCutoff c) (hr : 0 < r) (hs : r ≤ 1) (β : ℝ) (N : ℕ+) :
    ContDiffAt ℝ 2 (confined r β c) (0:Chart.Field N) :=
  Valid.smooth 2 (by simpa using marked_valid hc hs β N) hr

end ChargeLimit.BoxLaw
