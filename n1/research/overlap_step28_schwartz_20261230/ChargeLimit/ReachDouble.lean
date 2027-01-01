import ChargeLimit.ReachAdjacent

/-! A mixed second vertex leaves two incoming localization factors in the diagonal trace. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}
open Force (Face faces visits)
open FreeHessian (touched stars active member readL firstTerm localH probe Bound ray)
variable {i j k : I N} {f : Face N} {X Y Z : Chart.Field N}

lemma Core.bounded (g : Core q K) (i j : I N) : |inverse N i j| ≤ K :=
  (g.kernel _ _).trans (mul_le_of_le_one_right g.scale.le
    (pow_le_one₀ g.pos.le g.lt.le))

theorem double_bound (g : Core q K) (m : Bound M) (hm : 0 < M)
    (a : Damped q K x X) (b : Damped q K y Y) (i : I N) :
    |double X Y i i| ≤ slope q K M * K *
      (q ^ steps x (idx N i) * q ^ steps y (idx N i)) := by
  have hq := g.pos
  have hK := g.scale
  let B := M * (K/q * q ^ steps x (idx N i)) * (K/q * q ^ steps y (idx N i)) * K
  refine le_trans (sparse (two_support X Y) (R:=inverse N)
    (show 0 ≤ B by unfold B; positivity) (i:=i) (j:=i) ?_) (le_of_eq ?_)
  · intro p hi k _
    rw [abs_mul]
    apply mul_le_mul _ (g.bounded k i) (abs_nonneg _) (by positivity)
    apply (two_bound m X Y p i k).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (a.read hq g.lt hK.le (member.mp hi)) hm.le)
      (b.read hq g.lt hK.le (member.mp hi)) (norm_nonneg _) (by positivity)
  · unfold B slope
    ring

end ChargeLimit.LocalResponse
