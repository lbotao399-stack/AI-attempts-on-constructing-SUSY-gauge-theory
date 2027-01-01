import ChargeLimit.WhitneyCurl
import ChargeLimit.WhitneyEnergy

/-! Jensen on each transverse interpolation and translation invariance.
The 16 sites per cell exactly cancel the squared factor of one quarter. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

lemma jensen (f : Bit → ℝ) :
    ((∑ c, f c) / 16)^2 ≤ (∑ c, f c ^ 2) / 16 := by
  have h : (∑ c, f c)^2 ≤ ((Finset.univ : Finset Bit).card:ℝ) * ∑ c, f c ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_univ,sixteen,Nat.cast_ofNat] at h
  linarith only [h]

theorem average (f : Scalar N) (b : Bit) : mass (fun x => blend f x b) ≤ mass f := by
  rw [mass]
  refine le_trans (Finset.sum_le_sum (s:=Finset.univ) fun x _ =>
    jensen (fun c => f (x + offset (meet b c)))) ?_
  rw [← Finset.sum_div,Finset.sum_comm]
  have he (c : Bit) : ∑ x : Sites N, f (x+offset (meet b c))^2 = mass f :=
    translated f _
  simp only [he,Finset.sum_const,Finset.card_univ,sixteen,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

lemma plane_upper (F : Faces N) (i j : Fin 4) : mass (spread F i j) ≤ mass (F i j) := by
  rw [mass,sum (fun y => (spread F i j y)^2),Finset.sum_comm]
  simp only [spread_node,div_pow,← Finset.sum_div]
  have he := Finset.sum_le_sum (s:=(Finset.univ : Finset Bit)) fun b _ =>
    average (F i j) (lo (lo b i) j)
  simp only [Finset.sum_const,Finset.card_univ,sixteen,nsmul_eq_mul,Nat.cast_ofNat] at he
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<4^2),mul_comm]
  norm_num
  exact he

theorem spread_le (F : Faces N) : action (spread F) ≤ action F :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => plane_upper F i j

theorem upper (A : Edges N) : energy (up A) ≤ energy A := by
  rw [energy,curl_up]
  exact spread_le _

end ChargeLimit.Whitney
