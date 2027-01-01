import ChargeLimit.WhitneyTranslate
import ChargeLimit.WhitneyUpper

/-! Translation invariance removes the first-order term in the loss of
square norm under interpolation. This cancellation gives a quadratic error. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

def mix (f : Scalar N) (b : Bit) : Scalar N := fun x => blend f x b

lemma dot_mix (g f : Scalar N) (b : Bit) : dot g (mix f b) =
    (∑ c, dot g (translate f (offset (meet b c)))) / 16 := by
  simp only [dot,mix,blend,translate,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]

lemma mass_sub (g f : Scalar N) :
    mass (g-f) = mass g + mass f - 2 * dot f g := by
  simp only [mass,dot,Pi.sub_apply,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_assoc]
  simp_rw [mul_comm (f _) (g _)]
  ring

theorem variance (f : Scalar N) (b : Bit) :
    2 * (mass f - dot f (mix f b)) ≤ 16 * vary f := by
  have hk (c : Bit) : 2 * (mass f - dot f (translate f (offset (meet b c)))) ≤
      16 * vary f := by
    have he := cost f (meet b c)
    rw [mass_sub,show ∀ z, mass (translate f z) = mass f from translated f] at he
    linarith only [he]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun c _ => hk c)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const] at hh
  simp only [Finset.card_univ,sixteen,nsmul_eq_mul,Nat.cast_ofNat] at hh
  rw [dot_mix]
  linarith only [hh]

lemma loss (f : Scalar N) (b : Bit) : mass f ≤ mass (mix f b) + 16 * vary f := by
  have he := pos (mix f b - f)
  rw [mass_sub] at he
  linarith only [he,variance f b]

lemma error_sq (f : Scalar N) (b : Bit) : mass (mix f b - f) ≤ 16 * vary f := by
  have he : mass (mix f b) ≤ mass f := average f b
  rw [mass_sub]
  linarith only [he,variance f b]

theorem error (f : Scalar N) (b : Bit) : size (mix f b - f) ≤ 4 * rough f := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (rough_nonneg _))
  rw [size_sq,mul_pow,rough_sq,show (4:ℝ)^2 = 16 by norm_num]
  exact error_sq f b

end ChargeLimit.Whitney
