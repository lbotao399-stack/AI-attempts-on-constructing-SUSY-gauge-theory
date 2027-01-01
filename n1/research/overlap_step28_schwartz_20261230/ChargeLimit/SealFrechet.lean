import ChargeLimit.SealUniform

/-! Mixed Fréchet derivatives of the actual negative log marginal in coarse link coordinates. -/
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

def actual (β : ℝ) (c : SU2 → ℝ) (N : ℕ+) : Form N :=
  hessian (coarseFree β c) 0 - β • classical N

theorem Fit.regular (J : Fit η r) (h : Profile η c) (β : ℝ) (N : ℕ+) :
    ContDiffAt ℝ 2 (coarseFree β c) (0:Tree.Links N) := by
  obtain ⟨C,he⟩ := J.germ h β N
  have hd : ContDiffAt ℝ 2 (freeEnergy (confined r β c)) (extension N 0) := by
    rw [map_zero]
    exact J.smooth h _ _
  exact (contDiffAt_const.add (hd.comp 0 (extension N).contDiff.contDiffAt)).congr_of_eventuallyEq he

lemma Fit.first (J : Fit η r) (h : Profile η c) (β : ℝ) (N : ℕ+) :
    fderiv ℝ (coarseFree β c) =ᶠ[𝓝 (0:Tree.Links N)]
      fderiv ℝ (fun A => freeEnergy (confined r β c) (extension N A)) := by
  obtain ⟨C,he⟩ := J.germ h β N
  filter_upwards [he.fderiv (𝕜:=ℝ)] with A hh
  rw [hh,fderiv_const_add]

theorem Fit.stationary (J : Fit η r) (h : Profile η c) (hb : 0 < β) (N : ℕ+) :
    fderiv ℝ (coarseFree β c) (0:Tree.Links N) = 0 := by
  rw [(J.first h β N).self_of_nhds]
  apply ContinuousLinearMap.ext
  intro A
  have he := first_affine (A:=extension N) (e:=0) (b:=0) (g:=freeEnergy (confined r β c))
    (by rw [map_zero,zero_add]; exact J.smooth h N β) A
  simp only [map_zero,zero_add] at he
  rw [he]
  exact (J.coefficient h hb (Chart.optimum_mem A)).1

theorem Fit.frechet (J : Fit η r) (h : Profile η c) (β : ℝ) (N : ℕ+) :
    actual β c N = correction r β c N := by
  unfold actual correction
  congr 1
  rw [hessian,(J.first h β N).fderiv_eq]
  apply ContinuousLinearMap.ext
  intro A
  apply ContinuousLinearMap.ext
  intro B
  simpa only [map_zero,zero_add,ContinuousLinearMap.bilinearComp_apply] using!
    second_affine (A:=extension N) (e:=0) (b:=0) (g:=freeEnergy (confined r β c))
      (by rw [map_zero,zero_add]; exact J.smooth h N β) A B

end ChargeLimit.BoxLaw
