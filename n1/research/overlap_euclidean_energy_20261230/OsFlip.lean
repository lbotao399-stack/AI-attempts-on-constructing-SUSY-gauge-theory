import OsSlabClaim
import OsEntries

/-!
# Reversing an ordered product twice and computing its scalar coefficient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ} {E : Word R} {t : ℝ≥0}

theorem reflect_append (R : Alphabet L) (u v : List L) :
    reflected R (u ++ v) = reflected R v ++ reflected R u := by
  simp only [reflected,List.map_append,List.reverse_append]

theorem reflect_twice (b : Stable R) (w : List L) :
    reflected R (reflected R w) = w := by
  simp only [reflected,List.map_reverse,List.reverse_reverse,List.map_map,
    show R.flip ∘ R.flip = id from funext b.twice,List.map_id]

theorem internal_append (R : Alphabet L) (u v : List L) :
    internal R (u ++ v) = internal R u * internal R v := by
  induction u with
  | nil => simp [internal]
  | cons a u i => simp only [List.cons_append,internal,i,mul_assoc]

theorem internal_flip (R : Alphabet L) (u : List L) :
    internal R (reflected R u) = internal R u := by
  induction u with
  | nil => rfl
  | cons a u i =>
    rw [reflected,List.map_cons,List.reverse_cons]
    rw [internal_append,show internal R (u.map R.flip).reverse = _ from i]
    simp only [internal,R.rows_flip,mul_one,one_mul,mul_comm]

theorem sign_norm (n : ℕ) : conj (sign n) * sign n = 1 := by
  unfold sign
  rw [map_pow,map_neg,map_one,← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem internal_norm (R : Alphabet L) (u : List L) :
    conj (internal R u) * internal R u = 1 := by
  induction u with
  | nil => simp [internal]
  | cons a u i =>
    rw [internal,map_mul,mul_mul_mul_comm,sign_norm,i,one_mul]

#print axioms OsReflection.reflect_append
#print axioms OsReflection.reflect_twice
#print axioms OsReflection.internal_append
#print axioms OsReflection.internal_flip
#print axioms OsReflection.sign_norm
#print axioms OsReflection.internal_norm
end OsReflection
