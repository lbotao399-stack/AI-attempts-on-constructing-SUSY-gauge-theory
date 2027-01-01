import ChargeLimit.WhitneyVariance
import ChargeLimit.WhitneySchur

/-! The explicit trial action agrees with the coarse Wilson energy
up to two additional lattice differences, uniformly in the period. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

lemma plane_identity (F : Faces N) (i j : Fin 4) :
    mass (spread F i j) =
      (∑ b : Bit, mass (mix (F i j) (lo (lo b i) j))) / 16 := by
  rw [mass,sum (fun y => (spread F i j y)^2),Finset.sum_comm]
  simp only [spread_node,div_pow,← Finset.sum_div,mass,mix]
  norm_num

lemma plane_loss (F : Faces N) (i j : Fin 4) :
    mass (F i j) ≤ mass (spread F i j) + 16 * vary (F i j) := by
  rw [plane_identity]
  have he := Finset.sum_le_sum (s:=(Finset.univ : Finset Bit))
    (fun b _ => loss (F i j) (lo (lo b i) j))
  rw [Finset.sum_add_distrib] at he
  simp only [Finset.sum_const,Finset.card_univ,sixteen,nsmul_eq_mul,Nat.cast_ofNat] at he
  linarith only [he]

theorem spread_loss (F : Faces N) : action F ≤ action (spread F) + 16 * slope F := by
  simp only [action,slope,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => plane_loss F i j

theorem trial (A : Edges N) : energy A ≤ energy (up A) + 16 * slope (curl A) := by
  rw [energy,energy,curl_up]
  exact spread_loss (curl A)

end ChargeLimit.Whitney
