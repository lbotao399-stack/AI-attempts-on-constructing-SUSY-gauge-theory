import ChargeLimit.SealRadius
import ChargeLimit.SealInterior

/-! The physical density on a full coarse coordinate ball, uniform in the volume and the temperature. -/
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

def coarseFree (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) :=
  -Real.log (TreeHaar.density β c (Tree.lift A 1))

theorem Fit.uniform (J : Fit η r) (h : Profile η c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ+, ∃ D : ℝ, 0 < D ∧
      ∀ (β : ℝ) (A : Tree.Links N), ‖A‖ < δ →
        0 < TreeHaar.density β c (Tree.lift A 1) ∧
        TreeHaar.density β c (Tree.lift A 1) =
          Real.exp (β * (faces N).card) * D * confined r β c (extension N A) := by
  obtain ⟨a,ha,ha'⟩ := h.interior
  obtain ⟨δ,hd,hh⟩ := J.width h ha
  refine ⟨δ,hd,?_⟩
  intro N
  obtain ⟨D,hD,he⟩ := J.integrate h N
  refine ⟨D,hD,?_⟩
  intro β A hA
  obtain ⟨hs,hp,hv⟩ := hh hA
  refine ⟨ha'.positive h.valid (Chart.optimum_mem A) hs β,?_⟩
  rw [Laplace.exact_density β h.valid,he β A _ (Chart.optimum_mem A) hp hv,mul_assoc]
  rfl

lemma Fit.germ (J : Fit η r) (h : Profile η c) (β : ℝ) (N : ℕ+) :
    ∃ C : ℝ, coarseFree β c =ᶠ[𝓝 (0:Tree.Links N)]
      fun A => C + freeEnergy (confined r β c) (extension N A) := by
  obtain ⟨δ,hd,he⟩ := J.uniform h
  obtain ⟨D,hD,hh⟩ := he N
  refine ⟨-Real.log (Real.exp (β * (faces N).card) * D),?_⟩
  filter_upwards [ball_mem_nhds _ hd] with A hA
  obtain ⟨hp,hq⟩ := hh β A (by simpa using hA)
  have hk := mul_pos (Real.exp_pos (β * (faces N).card)) hD
  have ht := pos_of_mul_pos_right (hp.trans_eq hq) hk.le
  rw [coarseFree,hq,Real.log_mul hk.ne' ht.ne',freeEnergy,neg_add]

end ChargeLimit.BoxLaw
