import ChargeLimit.WhitneyAnchor
import ChargeLimit.WhitneyFlux
import ChargeLimit.WhitneyLoss

/-! The constant and varying parts of the trial curvature both have
small pairing with a vertical fluctuation. No inverse norm is used here. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable {Z : Faces (N*2)}

lemma bit_abs (v : Bit → ℝ) {C : ℝ} (h : ∀ b, |v b| ≤ C) :
    |∑ b, v b| ≤ 16 * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun b _ => h b)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,sixteen,nsmul_eq_mul,Nat.cast_ofNat]

lemma constant_bound (f : Scalar N) (hz : Z ∈ vertical N) (h : i ≠ j) :
    |∑ b : Bit, dot f (slice (Z i j) (offset b))| ≤ 64 * (rough f * total Z) := by
  have he := bit_abs _ (fun b => flux_price f hz (base b i j) i j)
  rw [anchor _ _ h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at he
  linarith only [he]

lemma varying_bound (f : Scalar N) (Z : Faces (N*2)) (i j : Fin 4) :
    |∑ b : Bit, dot (mix f (base b i j) - f) (slice (Z i j) (offset b))| ≤
      64 * (rough f * total Z) := by
  rw [show 64 * (rough f * total Z) = 16 * (4 * rough f * total Z) by ring]
  apply bit_abs
  intro b
  exact (cauchy _ _).trans (mul_le_mul (error _ _) (size_slice _ _ _ _)
    (size_nonneg _) (mul_nonneg (by norm_num) (rough_nonneg _)))

lemma weak (f : Scalar N) (hz : Z ∈ vertical N) (h : i ≠ j) :
    |∑ b : Bit, dot (mix f (base b i j)) (slice (Z i j) (offset b))| ≤
      128 * (rough f * total Z) := by
  have he := varying_bound f Z i j
  have hd (g v : Scalar N) : dot (g-f) v = dot g v - dot f v := by
    simp only [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp only [hd,Finset.sum_sub_distrib] at he
  have hb := constant_bound f hz h
  rw [abs_le] at he hb ⊢
  constructor <;> linarith only [he.1,he.2,hb.1,hb.2]

end ChargeLimit.Whitney
