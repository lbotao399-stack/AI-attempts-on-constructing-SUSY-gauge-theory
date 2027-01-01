import ChargeLimit.FourthScore

/-! Subtracting the linear fluctuation cancels the constant Wilson Hessian even off the optimal subspace. -/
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
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}

lemma centeredScore_eq (hu : ‖embed N u‖ < 1) (Y : Chart.Field N) (β : ℝ) :
    centeredScore β Y u = score β Y u - β * hessian wilson 0 Y (embed N u) := by
  have he : ContDiffAt ℝ 2 (energy β) (embed N u) :=
    (contDiffAt_const.mul (ordinary _)).add (barrier_smooth hu.le)
  have hd := ((along_first he Y).sub ((along_first (ordinary 0) Y).const_mul β)).sub
    ((along_second (ordinary 0) Y (embed N u)).const_mul β)
  rw [wilson_stationary,mul_zero,sub_zero] at hd
  apply (along_first (phase_two β u 0) Y).unique
  apply hd.congr_of_eventuallyEq
  have ht : Tendsto (line (embed N u) Y) (𝓝 (0:ℝ)) (𝓝 (embed N u)) := by
    simpa only [Chart.start] using (Chart.smooth_line (embed N u) Y).continuous.tendsto 0
  filter_upwards [ht.norm.eventually (gt_mem_nhds hu)] with t ht
  have hh : line 0 Y t + embed N u = line (embed N u) Y t := by
    rw [line,zero_add,add_comm,line]
  have hv : ‖line 0 Y t + embed N u‖ ≤ 1 := by rw [hh]; exact ht.le
  simp only [phase_physical β hv,hh,Pi.sub_apply]

lemma centeredScore_germ (hu : ‖embed N u‖ < 1) (Y : Chart.Field N) (β : ℝ) :
    centeredScore β Y =ᶠ[𝓝 u]
      fun v => score β Y v - β * hessian wilson 0 Y (embed N v) :=
  ((embed N).continuous.continuousAt.norm.eventually (gt_mem_nhds hu)).mono
    fun _ h => centeredScore_eq h Y β

lemma Region.centered_smooth (R : Region L r β) (hr : r < 1) (Y : Chart.Field N) :
    Smooth r (centeredScore β Y) := by
  intro u hu
  have he := centeredScore_germ ((in_cube le_rfl hu).trans_lt hr) Y β
  have hs : ContDiffAt ℝ 1 (fun v => score β Y v - β * hessian wilson 0 Y (embed N v)) u :=
    (R.score_smooth Y u hu).sub (contDiffAt_const.mul
      ((hessian wilson 0 Y).contDiff.comp (embed N).contDiff).contDiffAt)
  exact hs.congr_of_eventuallyEq he

theorem Region.partial_centered (R : Region L r β) (hr : r < 1) (hu : u ∈ closedBall 0 r)
    (Y : Chart.Field N) (i : I N) :
    partialAt (centeredScore β Y) i u =
      β * deviation Y (Chart.unit (idx N i)) u +
        hessian barrier (embed N u) Y (Chart.unit (idx N i)) := by
  have hd := (((R.score_smooth Y u hu).differentiableAt one_ne_zero).hasFDerivAt.sub
    (((hessian wilson 0 Y).hasFDerivAt.comp u (embed N).hasFDerivAt).const_mul β))
  have he := centeredScore_germ ((in_cube le_rfl hu).trans_lt hr) Y β
  have hv : fderiv ℝ (centeredScore β Y) u = _ :=
    (hd.congr_of_eventuallyEq he).fderiv
  have hh := R.partial_score hu Y i
  rw [stiffness,energy_hess (small L (R.bound hu))] at hh
  simp only [partialAt,hv,sub_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    embed_axis,deviation]
  unfold partialAt at hh
  rw [hh]
  ring

end ChargeLimit.BoxLaw
