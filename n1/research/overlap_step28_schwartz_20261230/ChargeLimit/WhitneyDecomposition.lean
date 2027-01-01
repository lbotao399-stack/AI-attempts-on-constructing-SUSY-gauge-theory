import ChargeLimit.WhitneyHessian
import ChargeLimit.WhitneyDerivative

/-! Test one force against arbitrary links. Lift only the part in the
Laplacian range. The discarded kernel pairs to zero with the deficit. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

lemma range_mass (f g : Scalar N) (h : lap (f - lap g) = 0) : mass (lap g) ≤ mass f := by
  have he : dot (lap g) f = mass (lap g) := by
    have hz := lap_self g (f-lap g)
    rw [h,dot_sub,dot_self,show dot g 0 = 0 by simp [dot]] at hz
    exact sub_eq_zero.mp hz
  have hp := pos (f-lap g)
  rw [mass_sub,he] at hp
  linarith only [hp]

theorem decompose (A : Edges N) : ∃ B : Edges N,
    lapEdges (A-lapEdges B) = 0 ∧ edgeNorm (lapEdges B) ≤ edgeNorm A := by
  choose B h using fun i => split (A i)
  exact ⟨B,funext h,Real.sqrt_le_sqrt
    (Finset.sum_le_sum fun i _ => range_mass (A i) (B i) (h i))⟩

theorem mixed_lap (A B : Edges N) : |remainder A B| ≤
    1048640 * (edgeNorm (lapEdges A) * edgeNorm (lapEdges B)) := by
  refine (mixed A B).trans ?_
  have he := mul_le_mul (twice A) (twice B) (roughness_nonneg _)
    (mul_nonneg (by norm_num) (edgeNorm_nonneg _))
  linarith only [he]

lemma zero_part (A : Edges N) (h : lapEdges B = 0) : remainder A B = 0 := by
  have he := mixed_lap A B
  rw [h,show edgeNorm (0 : Edges N) = 0 by simp [edgeNorm,edgeMass,mass],
    mul_zero,mul_zero] at he
  exact abs_nonpos_iff.mp he

end ChargeLimit.Whitney
