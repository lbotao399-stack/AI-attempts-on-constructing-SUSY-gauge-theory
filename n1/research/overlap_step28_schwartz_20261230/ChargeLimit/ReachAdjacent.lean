import ChargeLimit.ReachVertices

/-! Bounds for a vertex composed with the actual covariance in a single matrix row. -/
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

lemma Core.neighbor (h : Core q K) (hi : i ∈ touched f) (hk : k ∈ touched f) (j : I N) :
    |inverse N k j| ≤ K/q * q ^ steps (idx N i) (idx N j) := by
  have he : Near 1 (idx N k) (idx N i) := Chart.together (member.mp hk) (member.mp hi)
  refine (h.kernel _ _).trans ?_
  rw [comm (idx N k),comm (idx N i)]
  exact (mul_le_mul_of_nonneg_left (LocalResponse.neighbor h.pos h.lt he)
    h.scale.le).trans_eq (by ring)

def slope (q K M : ℝ) := 72 * M * (K/q)^2

theorem single_bound (g : Core q K) (m : Bound M) (hm : 0 < M)
    (a : Damped q K x X) (i j : I N) :
    |single X i j| ≤ slope q K M * q ^ steps x (idx N i) *
      q ^ steps (idx N i) (idx N j) := by
  have hq := g.pos
  have hK := g.scale
  let b := M * (K/q * q ^ steps x (idx N i)) * (K/q * q ^ steps (idx N i) (idx N j))
  refine le_trans (sparse (one_support X) (R:=inverse N)
    (show 0 ≤ b by unfold b; positivity) (i:=i) (j:=j) ?_) (le_of_eq ?_)
  · intro p hi k hk
    rw [abs_mul]
    exact mul_le_mul ((one_bound m hm.le _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (a.read hq g.lt hK.le (member.mp hi)) hm.le))
      (g.neighbor hi hk j) (abs_nonneg _) (by positivity)
  · unfold b slope
    ring

end ChargeLimit.LocalResponse
