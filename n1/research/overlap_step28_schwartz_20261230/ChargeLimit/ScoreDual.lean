import ChargeLimit.ScoreForce
import ChargeLimit.ScoreMaxwell

/-! Duality yields a fourth-difference ℓ² bound on the entire table of induced forces. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

open Whitney (lapEdges edgeNorm)

def difference (A : Edges N) : Edges N :=
  fun i x => inducedForce A (x,i) - maxwell A (x,i)

lemma basis (A : Edges N) : (∑ i, ∑ x, A i x • needle (x,i)) = A := by
  funext j y
  simp [Finset.sum_apply,needle,smul_eq_mul,mul_ite,ite_and]

lemma coordinates_sum (A B : Edges N) :
    Whitney.remainder A B = 2 * ∑ j, ∑ x, B j x * difference A j x := by
  have he : Whitney.remainder A B =
      ∑ j, ∑ x, B j x * Whitney.remainder A (needle (x,j)) := by
    change Whitney.kernel N A B = _
    conv_lhs => rw [← basis B]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  rw [he]
  simp only [Whitney.remainder,divergence,difference,inducedForce,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem all_links (A : Edges N) :
    edgeNorm (difference A) ≤ 524320 * edgeNorm (lapEdges (lapEdges A)) := by
  have h := Whitney.strong A (difference A)
  have he := coordinates_sum A (difference A)
  simp only [← sq] at he
  change Whitney.remainder A (difference A) = 2 * Whitney.edgeMass (difference A) at he
  rw [← Whitney.edgeNorm_sq] at he
  change |Whitney.remainder A (difference A)| ≤ _ at h
  rw [he,abs_of_nonneg (by positivity)] at h
  rcases (Whitney.edgeNorm_nonneg (difference A)).eq_or_lt with hz|hp
  · rw [← hz]
    exact mul_nonneg (by norm_num) (Whitney.edgeNorm_nonneg _)
  exact le_of_mul_le_mul_right (by linarith only [h]) hp

end ChargeLimit.Tree
