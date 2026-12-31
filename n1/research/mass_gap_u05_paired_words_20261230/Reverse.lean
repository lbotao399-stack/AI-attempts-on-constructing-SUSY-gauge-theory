import PairedWords.Brackets
import PairedWords.Parity

/-! Reversal of an arbitrary ordered word, with no distinctness requirement. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open TwistedVacuum
variable {A I : Type} [NormedRing A] [NormedAlgebra ℂ A]

theorem through (T : I → A) (h : ∀ i j, ac (T i) (T j) = 0) (w : List I) (i : I) :
    (w.map T).reverse.prod * T i =
    signBit (oddList w) • (T i * (w.map T).reverse.prod) := by
  induction w with
  | nil => simp [signBit,oddList]
  | cons j w ih =>
    have e : T j * T i = -(T i * T j) := eq_neg_of_add_eq_zero_left (h j i)
    simp only [List.map_cons,List.reverse_cons,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one,oddList,sign_flip]
    rw [mul_assoc,e,mul_neg,← mul_assoc,ih,smul_mul_assoc,neg_smul,mul_assoc]

theorem eta_next (q : Bool) :
    signBit q * (Complex.I * eta q) = eta (!q) := by
  cases q <;> simp [eta,signBit]

theorem reverse_phase (T D : I → A) (h : ∀ i j, ac (T i) (T j) = 0)
    (e : ∀ i, Complex.I • D i = T i) (w : List I) :
    (w.map T).reverse.prod = eta (oddList w) • (w.map D).prod := by
  induction w with
  | nil => simp [eta,oddList]
  | cons j w ih =>
    simp only [List.map_cons,List.reverse_cons,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one,oddList]
    rw [through T h,ih,← e j,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,mul_assoc,eta_next]

theorem map_parity {J : Type} (v : I → J) (w : List I) :
    oddList (w.map v) = oddList w := by
  induction w <;> simp_all [oddList]

#print axioms PairedWords.through
#print axioms PairedWords.eta_next
#print axioms PairedWords.reverse_phase
#print axioms PairedWords.map_parity

end PairedWords
end
