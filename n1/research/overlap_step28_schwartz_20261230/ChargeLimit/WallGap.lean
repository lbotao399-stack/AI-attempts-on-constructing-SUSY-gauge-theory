import ChargeLimit.WallPerturb

/-! A uniform weighted gap for the actual constrained Wilson Hessian in the entire small chart. -/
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

def tolerance (L : Bounds c) := 1 / (4608 * L.B)

lemma tolerance_pos (L : Bounds c) : 0 < tolerance L := by
  have := L.B_pos
  unfold tolerance
  positivity

lemma tolerance_le (L : Bounds c) : tolerance L ≤ 1 := by
  have := L.B_pos
  rw [tolerance,div_le_iff₀ (by positivity)]
  linarith [L.large]

theorem weighted_gap (L : Bounds c) (hw : Slow (tolerance L) W) (hx : ‖X‖ ≤ L.radius)
    (hy : Chart.Free Y) :
    Chart.sq Y ≤ 256 * hessian (action c 0) X (W * Y) (W⁻¹ * Y) := by
  have hd := tolerance_pos L
  have hb := L.B_pos
  have he : |hessian (action c 0) X (W * Y) (W⁻¹ * Y) -
      hessian (action c 0) X Y Y| ≤ Chart.sq Y / 256 := by
    have ha := (L.ready L.zero_le hx).second
    rw [ha,ha,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun f _ => local_error L hw hd.le (tolerance_le L) hx f Y).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (Chart.incidence Y)
      (show 0 ≤ 3*L.B*tolerance L by positivity)).trans_eq ?_
    unfold tolerance
    field_simp
    ring
  linarith only [(abs_le.mp he).1,L.lower L.zero_le hx hy]

def metric (W : Chart.Field N) : I N → ℝ := fun i => W (idx N i)^2

lemma Slow.metric_pos (hw : Slow δ W) (i : I N) : 0 < metric W i :=
  sq_pos_of_pos (hw.pos _)

lemma metric_inverse (W : Chart.Field N) :
    (fun i => (metric W i)⁻¹) = metric W⁻¹ := by funext i; simp [metric]

lemma weight_one (L : Bounds c) (N : ℕ+) : Slow (tolerance L) (1 : Chart.Field N) := by
  refine ⟨fun _ => one_pos, fun {x y} _ => ?_⟩
  simpa using (tolerance_pos L).le

end ChargeLimit.BoxLaw
