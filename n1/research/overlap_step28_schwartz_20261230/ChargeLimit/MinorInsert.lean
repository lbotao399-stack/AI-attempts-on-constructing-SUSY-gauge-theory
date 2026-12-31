import ChargeLimit.MinorDrop
import ChargeLimit.MinorPair

/-! Insertions by deletion and replacement, in original word order.
The identity also holds for singular and non-normal matrices. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
variable {n : Type} [Fintype n] [DecidableEq n]

def replacePair (p q : n) (A : Matrix n n ℂ) :=
  compress p (compress q A) + twin p q

lemma replace_alt {A : Matrix n n ℂ} (ha : Aᵀ = -A) (p q : n) :
    (replacePair p q A)ᵀ = -replacePair p q A := by
  rw [replacePair,Matrix.transpose_add,compress_alt (compress_alt ha q) p,twin_alt,neg_add]

theorem insert (A : Matrix n n ℂ) (p q : n) {l : List n} (h : p ∉ l) :
    berezinOn (gaussianOn A * word (p::q::l)) =
      berezinOn (gaussianOn (replacePair p q A) * word l) := by
  have he : word (p::q::l) = gen p * gen q * word l := by simp [word,mul_assoc]
  rw [replacePair,grow,mul_add,mul_one,add_mul,map_add,deleted h,zero_add,
    drop_both,he,← mul_assoc (gaussianOn A)]

end ChargeLimit.Minor
