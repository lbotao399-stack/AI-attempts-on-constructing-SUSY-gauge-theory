import ChargeLimit.SealRay

/-! The actual log ratio and its positivity on a common germ. All Haar constants cancel before differentiation. -/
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

lemma Fit.positive (J : Fit η r) (h : Profile η c) (N : ℕ+) (β : ℝ) :
    0 < confined r β c (0:Chart.Field N) := by
  obtain ⟨D,hD,he⟩ := J.ray h (Chart.optimum_mem (0:Tree.Links N))
  have hp := he.self_of_nhds β
  rw [(Tree.lifted _).cold,zero_smul] at hp
  exact pos_of_mul_pos_right ((Laplace.positive β h.valid N).trans_eq hp) hD.le

theorem Fit.log (J : Fit η r) (h : Profile η c) (hx : Chart.Fiber A X) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ β,
      0 < confined r β c (t • X) ∧
      Laplace.rate β c (Tree.lift A t) = (4/β) *
        (freeEnergy (confined r β c) (t • X) - freeEnergy (confined r β c) (0:Chart.Field N)) := by
  obtain ⟨D,hD,he⟩ := J.ray h hx
  have h0 := he.self_of_nhds
  rw [(Tree.lifted _).cold,zero_smul] at h0
  filter_upwards [he,(Laplace.tendsto_cold (Tree.lifted A)).eventually
    (Laplace.near_one h.valid N)] with t ht hv
  intro β
  have hp := pos_of_mul_pos_right ((hv.1.partition_pos h.valid β).trans_eq (ht β)) hD.le
  refine ⟨hp,?_⟩
  rw [Laplace.rate_eq h.valid hv.1,Laplace.free,Laplace.free,h0,ht,
    Real.log_mul hD.ne' hp.ne',Real.log_mul hD.ne' (J.positive h N β).ne',
    freeEnergy,freeEnergy]
  ring

end ChargeLimit.BoxLaw
