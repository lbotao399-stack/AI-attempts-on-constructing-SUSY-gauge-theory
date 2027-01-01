import ChargeLimit.TiltTail
import ChargeLimit.ReachWeighted

/-! Single-index real space for the free links and its exact inclusion into the full chart. -/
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

abbrev Flat (N : ℕ+) := I N → ℝ

def pack (N : ℕ+) : Flat N →ₗ[ℝ] FreeHessian.U N where
  toFun u e a := u (e,a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def embed (N : ℕ+) : Flat N →L[ℝ] Chart.Field N :=
  ((FreeHessian.extend N).comp (pack N)).toContinuousLinearMap

def project (N : ℕ+) : Chart.Field N →L[ℝ] Flat N :=
  LinearMap.toContinuousLinearMap {
    toFun X i := X (idx N i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

@[simp] lemma embedded (u : Flat N) (i : I N) : embed N u (idx N i) = u i :=
  FreeHessian.at_idx (pack N u) i

lemma free (u : Flat N) : Chart.Free (embed N u) := FreeHessian.free _

@[simp] lemma project_embed (u : Flat N) : project N (embed N u) = u := funext (embedded u)

lemma embed_project (h : Chart.Free X) : embed N (project N X) = X := by
  funext x
  by_cases hx : x.1 ∈ range (TreeHaar.reserved N)
  · rw [free _ _ hx,h x hx]
  obtain ⟨i,rfl⟩ := FreeHessian.complete x hx
  exact embedded _ _

lemma embed_norm (u : Flat N) : ‖embed N u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => ?_
  by_cases hx : x.1 ∈ range (TreeHaar.reserved N)
  · rw [free _ _ hx,norm_zero]
    exact norm_nonneg _
  obtain ⟨i,rfl⟩ := FreeHessian.complete x hx
  rw [embedded]
  exact norm_le_pi_norm u i

lemma embed_axis (i : I N) : embed N (Brascamp.Mesh.axis i) = Chart.unit (idx N i) := by
  rw [← embed_project (FreeHessian.unit_free i)]
  congr 1
  funext j
  change Brascamp.Mesh.axis i j = Chart.unit _ (idx N j)
  simp [Brascamp.Mesh.axis,Chart.unit,Pi.single_apply,eq_comm]

lemma embed_sq (u : Flat N) : Chart.sq (embed N u) = ∑ i, (u i)^2 := by
  symm
  refine Fintype.sum_of_injective (idx N) (idx N).injective _ _ ?_ ?_
  · intro x hx
    have hh : x.1 ∈ range (TreeHaar.reserved N) :=
      by_contra fun h => hx (FreeHessian.complete _ h)
    rw [free _ _ hh]
    norm_num
  intro i
  rw [embedded]

end ChargeLimit.BoxLaw
