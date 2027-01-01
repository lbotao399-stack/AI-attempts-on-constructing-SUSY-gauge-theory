import ChargeLimit.WhitneyRange
import ChargeLimit.WhitneyVariance

/-! Curl followed by a first difference has norm bounded by twice
the componentwise positive Laplacian in the ordered-plane convention. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

def lapEdges (A : Edges N) : Edges N := fun i => lap (A i)
def edgeMass (A : Edges N) := ∑ i, mass (A i)
def edgeNorm (A : Edges N) := Real.sqrt (edgeMass A)

lemma edge_positive (A : Edges N) : 0 ≤ edgeMass A :=
  Finset.sum_nonneg fun _ _ => pos _

lemma edgeNorm_sq (A : Edges N) : edgeNorm A ^ 2 = edgeMass A := Real.sq_sqrt (edge_positive _)
lemma edgeNorm_nonneg (A : Edges N) : 0 ≤ edgeNorm A := Real.sqrt_nonneg _

lemma mass_sub_le (f g : Scalar N) : mass (f-g) ≤ 2 * (mass f + mass g) := by
  rw [mass,mass,mass,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Pi.sub_apply]
  linarith only [sq_nonneg (f x + g x)]

lemma vary_sub (f g : Scalar N) : vary (f-g) ≤ 2 * (vary f + vary g) := by
  rw [vary,vary,vary,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [diff_sub]
  exact mass_sub_le _ _

theorem hessian (A : Edges N) : slope (curl A) ≤ 4 * edgeMass (lapEdges A) := by
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    vary_sub (diff i (A j)) (diff j (A i))) ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => vary (diff i (A j)))]
  simp only [edgeMass,lapEdges,second_mass]
  exact le_of_eq (by ring)

lemma twice (A : Edges N) : roughness (curl A) ≤ 2 * edgeNorm (lapEdges A) := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (edgeNorm_nonneg _))
  rw [mul_pow,roughness_sq,edgeNorm_sq,show (2:ℝ)^2=4 by norm_num]
  exact hessian _

end ChargeLimit.Whitney
