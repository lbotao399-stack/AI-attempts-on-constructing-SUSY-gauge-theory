import ChargeLimit.WallLaw

/-! Linearity and zero first moments for arbitrary linear readings on the Wilson cube. -/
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
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}

lemma avg_congr (hr : 0 < r) (β : ℝ) (he : ∀ u ∈ closedBall 0 r, F u = G u) :
    avg r β F = avg r β G := Brascamp.Mesh.mean_congr hr _ he

lemma avg_scale (a r β : ℝ) (F : Flat N → ℝ) :
    avg r β (fun u => a * F u) = a * avg r β F := Brascamp.Mesh.mean_scale _ _ _ _

lemma Region.const (R : Region L r β) (N : ℕ+) (a : ℝ) :
    avg r β (fun _ : Flat N => a) = a := Brascamp.Mesh.mean_const R.pos (R.law N) _

lemma Region.add (R : Region L r β) (hf : Regular r F) (hg : Regular r G) :
    avg r β (fun u => F u + G u) = avg r β F + avg r β G :=
  Brascamp.Mesh.mean_add R.pos (R.law N) hf hg

lemma Region.sub (R : Region L r β) (hf : Regular r F) (hg : Regular r G) :
    avg r β (fun u => F u - G u) = avg r β F - avg r β G :=
  Brascamp.Mesh.mean_sub R.pos (R.law N) hf hg

lemma Region.finite_sum {J : Type} (R : Region L r β) (s : Finset J)
    {g : J → Flat N → ℝ} (hg : ∀ j ∈ s, Regular r (g j)) :
    avg r β (fun u => ∑ j ∈ s, g j u) = ∑ j ∈ s, avg r β (g j) := by
  unfold avg mean Brascamp.Mesh.moment
  simp only [Finset.mul_sum,integral_finsetSum s (fun j hj =>
    (hg j hj).weighted (R.law N) R.pos),Finset.sum_div]

lemma Region.dominated (R : Region L r β) (hf : Regular r F) (hg : Regular r G)
    (he : ∀ u ∈ closedBall 0 r, |F u| ≤ G u) : |avg r β F| ≤ avg r β G :=
  Brascamp.Mesh.mean_bound R.pos (R.law N) hf hg he

lemma Region.linear (R : Region L r β) (A : Flat N →ₗ[ℝ] ℝ) : avg r β A = 0 := by
  let g := fun i (u : Flat N) => A (Brascamp.Mesh.axis i) * u i
  have he : (fun u => ∑ i, g i u) = A := by
    funext u
    conv_rhs => rw [← Brascamp.Mesh.axes u,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have hg (i) : Regular r (g i) := fun u _ => continuousAt_const.mul (continuousAt_apply i u)
  rw [← he,R.finite_sum _ (fun i _ => hg i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold g
  rw [avg_scale,avg,centered R.pos β N i,mul_zero]

end ChargeLimit.BoxLaw
