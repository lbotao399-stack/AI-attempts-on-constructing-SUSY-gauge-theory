import ChargeLimit.FringeStationary

/-! A single reference measure for partition ratios and all mixed second derivatives. -/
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
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}

def relativeH (β : ℝ) (P : Chart.Field N → ℝ) (Y Z : Chart.Field N) (u : Flat N) :=
  hessian P (embed N u) Y Z / density (potential β) u

lemma density_pos (β : ℝ) (u : Flat N) : 0 < density (potential β) u := Real.exp_pos _

lemma Region.relative (R : Region L r β) (h : Valid r 2 P 0) (Y Z : Chart.Field N) :
    Regular r (relativeH β P Y Z) := by
  intro u hu
  have hs := h u hu
  rw [zero_add] at hs
  have hc := (Chart.continuous_hessian hs).comp (f:=embed N) (embed N).continuous.continuousAt
  exact ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const).div
    (R.law N u hu).continuousAt.neg.rexp (density_pos β u).ne'

lemma Region.average_hessian (R : Region L r β) (h : Valid r 2 P 0) (Y Z : Chart.Field N) :
    hessian (slice r P) 0 Y Z / partition r β (0:Chart.Field N) =
      avg r β (relativeH β P Y Z) := by
  rw [h.second R.pos,partition_zero,avg,mean,moment]
  congr 1
  apply setIntegral_congr_fun (Brascamp.Mesh.measurable_domain _ _)
  intro u _
  simp only [zero_add,relativeH,mul_div_cancel₀ _ (density_pos β u).ne']

def retain (c : SU2 → ℝ) (u : Flat N) := cutoff c (embed N u)

lemma mass_ratio (r β : ℝ) (c : SU2 → ℝ) (N : ℕ+) :
    confined r β c (0:Chart.Field N) / partition r β (0:Chart.Field N) =
      avg r β (retain (N:=N) c) := by
  simp only [confined,slice,marked,Pi.mul_apply,zero_add,partition_zero,avg,mean,moment]
  rfl

lemma retain_regular (h : IsCutoff c) (N : ℕ+) (r : ℝ) :
    Regular r (retain (N:=N) c) := fun _ _ =>
  ((cutoff_smooth h N).continuous.comp (embed N).continuous).continuousAt

end ChargeLimit.BoxLaw
