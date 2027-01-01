import ChargeLimit.GaussNormalize

/-! The normalizing map pulls the Hessian square back to the sum of the actual coordinate squares. -/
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

namespace Gaussian
open Module LinearMap.BilinForm
open LocalHaar (Space)

variable {T : Space E ≃ₗ[ℝ] Space E}

def Frame (A : Links E → ℝ) (T : Space E ≃ₗ[ℝ] Space E) :=
  ∀ i j : Axis E, bilinear A (T (basis E i)) (T (basis E j)) = if i = j then 1 else 0

namespace Frame

lemma column (h : Frame A T) (u : Space E) (i : Axis E) :
    bilinear A (T (basis E i)) (T u) = (basis E).repr u i := by
  have he := congrArg (fun v => bilinear A (T (basis E i)) (T v)) ((basis E).sum_repr u)
  rw [← he]
  unfold Frame at h
  simp only [map_sum,map_smul,smul_eq_mul,h]
  simp

lemma square (h : Frame A T) (u : Space E) : form A (T u) = size u := by
  change bilinear A (T u) (T u) = _
  have he := congrArg (fun v => bilinear A (T v) (T u)) ((basis E).sum_repr u)
  rw [← he]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,h.column,
    component,← pow_two]
  exact Fintype.sum_prod_type (fun i : Axis E => (u i.1 i.2)^2)

end Frame

end Gaussian

end ChargeLimit.Asymptotic
