import ChargeLimit.WhitneyTransfer
import ChargeLimit.WhitneyDecomposition

/-! A four-difference bound for the change in the effective force.
The test direction is arbitrary, even a single link. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

theorem strong (A B : Edges N) :
    |wilson A B - induced A B| ≤
      1048640 * (edgeNorm (lapEdges (lapEdges A)) * edgeNorm B) := by
  obtain ⟨D,hd,hm⟩ := decompose B
  have he := zero_part A hd
  rw [symmetric,rem_sub,symmetric B A,symmetric (lapEdges D) A,← transfer] at he
  change |remainder A B| ≤ _
  rw [sub_eq_zero.mp he]
  exact (mixed_lap (lapEdges A) D).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (edgeNorm_nonneg _)) (by norm_num))

theorem principal (A B : Edges N) :
    |_root_.deriv (fun t : ℝ => (energy (A+t • B) - schur (A+t • B)) / 2) 0| ≤
      1048640 * (edgeNorm (lapEdges (lapEdges A)) * edgeNorm B) := by
  have he : HasDerivAt (fun t : ℝ => (energy (A+t • B) - schur (A+t • B)) / 2)
      (wilson A B - induced A B) 0 := by
    simp_rw [sub_div]
    exact (original A B).sub (force A B)
  rw [he.deriv]
  exact strong A B

theorem eigen (A B : Edges N) {q : ℝ} (hq : lapEdges A = q • A) :
    |wilson A B - induced A B| ≤ 1048640 * q^2 * edgeNorm A * edgeNorm B := by
  have hs : lapEdges (q • A) = q • lapEdges A := by
    funext i
    exact map_smul (operator N) q (A i)
  have ht : edgeNorm ((q*q) • A) = q^2 * edgeNorm A := by
    have he : edgeMass ((q*q) • A) = (q^2)^2 * edgeMass A := by
      simp only [edgeMass,mass,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum,← sq q]
    rw [edgeNorm,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
    rfl
  refine (strong A B).trans_eq ?_
  rw [hq,hs,hq,smul_smul,ht]
  ring

end ChargeLimit.Whitney
