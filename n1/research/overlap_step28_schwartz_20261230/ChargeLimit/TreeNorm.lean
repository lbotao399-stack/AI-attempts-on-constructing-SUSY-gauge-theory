import ChargeLimit.TreeCoordinates
import ChargeLimit.ForceTrace

/-! The squared operator norm of a physical generator, including the fundamental trace normalization. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

variable {v w : Vec} {f g : ℝ → SU2}

def lengthSq (v : Vec) := ∑ a, (v a)^2

lemma lengthSq_nonneg (v : Vec) : 0 ≤ lengthSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma square (v : Vec) : star (gen v) * gen v =
    ((lengthSq v:ℂ)/4) • (1:Mat) := by
  rw [skew,neg_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lengthSq,gen,pauli,Fin.sum_univ_three] <;>
    ring_nf <;> simp <;> ring

lemma norm_sq (v : Vec) : ‖gen v‖^2 = lengthSq v / 4 := by
  rw [sq,← CStarRing.norm_star_mul_self,square,norm_smul,norm_one,mul_one,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (lengthSq_nonneg _)]
  norm_num

end ChargeLimit.Tree
