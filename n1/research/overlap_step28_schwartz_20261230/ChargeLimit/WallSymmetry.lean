import ChargeLimit.WallLower
import ChargeLimit.ProbeSpin

/-! The half-open cube agrees almost everywhere with the symmetric closed chart. Color reflections preserve its Lebesgue integral. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}

open Brascamp.Mesh (domain)

lemma closed_ae {ι : Type} [Fintype ι] (hr : 0 < r) :
    domain ι r =ᵐ[volume] closedBall 0 r := by
  have he : ∀ᵐ x : ι → ℝ, x ∉ sphere 0 r := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_mem_eq] using! Measure.addHaar_sphere_of_ne_zero (volume : Measure (ι → ℝ)) 0 hr.ne'
  filter_upwards [he] with x hx
  apply propext
  refine ⟨fun h => Brascamp.Mesh.radius hr h,fun h i _ => ?_⟩
  have hh : ‖x‖ < r := by
    change x ∈ closedBall 0 r at h
    rw [mem_closedBall,dist_zero_right] at h
    rw [mem_sphere,dist_zero_right] at hx
    exact lt_of_le_of_ne h hx
  have hi := (norm_le_pi_norm x i).trans_lt hh
  rw [Real.norm_eq_abs,abs_lt] at hi
  exact ⟨hi.1.le,hi.2⟩

def change (a b : Fin 3) : ℝ ≃ᵐ ℝ :=
  if a = b then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ

def reflect (N : ℕ+) (a : Fin 3) : Flat N ≃ᵐ Flat N :=
  MeasurableEquiv.piCongrRight fun i => change a i.2

lemma reflected (a : Fin 3) (u : Flat N) (i : I N) :
    reflect N a u i = Laplace.Probe.flip (some a) i.2 (u i) := by
  change change a i.2 (u i) = _
  by_cases h : a = i.2 <;> simp [change,h,Laplace.Probe.flip]

lemma preserves (N : ℕ+) (a : Fin 3) : MeasurePreserving (reflect N a) volume volume := by
  apply measurePreserving_pi (fun _ => volume) (fun _ => volume) (f:=fun i : I N => ⇑(change a i.2))
  intro i
  unfold change
  split
  · exact MeasurePreserving.id _
  exact Measure.measurePreserving_neg _

lemma reflect_cube (a : Fin 3) (N : ℕ+) (hr : 0 < r) :
    (reflect N a) ⁻¹' closedBall 0 r = closedBall 0 r := by
  ext u
  simp only [mem_preimage,mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr.le]
  apply forall_congr'
  intro i
  rw [reflected,Laplace.Probe.flip]
  split <;> simp

end ChargeLimit.BoxLaw
