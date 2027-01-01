import ChargeLimit.MarginSmooth
import ChargeLimit.MarginGibbs

/-! Exact identification of the averaged response with the negative logarithmic Hessian of the translated compact integral. -/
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
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}

open Brascamp.Mesh (domain density total moment)

def partition (r β : ℝ) (X : Chart.Field N) := slice r (boltz (energy β)) X

lemma partition_zero (r β : ℝ) (N : ℕ+) :
    partition r β (0:Chart.Field N) = total r (potential (N:=N) β) := by
  simp only [partition,slice,zero_add]
  rfl

lemma Region.valid (R : Region L r β) (N : ℕ+) :
    Valid r 2 (boltz (energy β)) (0:Chart.Field N) := by
  intro u hu
  rw [zero_add]
  exact (smooth L (R.bound hu) β).neg.exp

lemma Region.part_smooth (R : Region L r β) (N : ℕ+) :
    ContDiffAt ℝ 2 (partition r β) (0:Chart.Field N) := by
  exact Valid.smooth 2 (by simpa using R.valid N) R.pos

lemma Region.first (R : Region L r β) (Y : Chart.Field N) :
    fderiv ℝ (partition r β) 0 Y / partition r β (0:Chart.Field N) =
      -avg r β (score β Y) := by
  rw [partition_zero,show partition (N:=N) r β = slice r (boltz (energy β)) from rfl,
    (R.valid N).first R.pos,avg,mean,moment,← neg_div,← integral_neg]
  congr 1
  apply setIntegral_congr_fun (Brascamp.Mesh.measurable_domain _ _)
  intro u hu
  have hx := R.bound (Brascamp.Mesh.radius R.pos hu)
  simp only [zero_add,boltz_first (smooth L hx β),mul_neg]
  rfl

lemma Region.second (R : Region L r β) (Y Z : Chart.Field N) :
    hessian (partition r β) 0 Y Z / partition r β (0:Chart.Field N) =
      avg r β (score β Y * score β Z) - avg r β (stiffness β Y Z) := by
  have hh : Regular r (score β Y * score β Z) :=
    (R.score_smooth Y).regular.mul (R.score_smooth Z).regular
  rw [partition_zero,show partition (N:=N) r β = slice r (boltz (energy β)) from rfl,
    (R.valid N).second R.pos,← R.sub hh (R.stiff Y Z),avg,mean,moment]
  congr 1
  apply setIntegral_congr_fun (Brascamp.Mesh.measurable_domain _ _)
  intro u hu
  have hx := R.bound (Brascamp.Mesh.radius R.pos hu)
  simp only [zero_add,boltz_second (smooth L hx β)]
  rfl

theorem Region.identity (R : Region L r β) (Y Z : Chart.Field N) :
    hessian (freeEnergy (partition r β)) 0 Y Z = BoxLaw.response r β Y Z := by
  have hp : 0 < partition r β (0:Chart.Field N) := by
    rw [partition_zero]
    exact (R.law N).positive R.pos
  rw [log_second (R.part_smooth N) hp.ne',R.first,R.first,R.second]
  unfold BoxLaw.response Brascamp.Mesh.covariance avg
  ring

end ChargeLimit.BoxLaw
