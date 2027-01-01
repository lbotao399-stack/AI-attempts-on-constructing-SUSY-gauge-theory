import ActualPhysicalUpperRead432
import ActualPhysicalPairPolynomial432

/-! Exact ordered reflected-positive polynomial source, with one physical
coefficient per input word pair. No independent gauge draws. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate
open ActualHeatHalfWord432
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def upperLetters (w : List (Bool × Q)) : List (Letter (Bool × Q)) :=
  w.map fun p => (!p.1,(true,p.2))
def lowerLetters (w : List (Bool × Q)) : List (Letter (Bool × Q)) :=
  w.map fun p => (p.1,(false,p.2))

theorem word_upper_action (r : State Q) (w : List (Bool × Q)) (M : Carrier Q) :
    word (twoSides r) (upperLetters w) M=nativeUpperAction w M := by
  induction w with
  | nil => simp [upperLetters,word,nativeUpperAction]
  | cons q w ih =>
    rcases q with ⟨p,i⟩
    simp only [upperLetters,List.map_cons,word_cons,mul_apply_eq_comp,letter,
      twoSides,sideAct,nativeUpperAction,ih]
    cases p <;> rfl

theorem word_lower_action (r : State Q) (w : List (Bool × Q)) (M : Carrier Q) :
    word (twoSides r) (lowerLetters w) M=nativeLowerAction w M := by
  induction w with
  | nil => simp [lowerLetters,word,nativeLowerAction]
  | cons q w ih =>
    rcases q with ⟨p,i⟩
    simp only [lowerLetters,List.map_cons,word_cons,mul_apply_eq_comp,letter,
      twoSides,sideAct,nativeLowerAction,ih]
    cases p <;> rfl

def physicalMarkedTerms {J K : Type} [Fintype J] [Fintype K]
    (w : J→List (Bool × Q)) (z : K→List (Bool × Q))
    (c : J→ℂ) (d : K→ℂ) : OrderedPolynomial (Bool × Q) :=
  (Finset.univ.toList : List (J×K)).map fun ij =>
    (star (c ij.1)*d ij.2*physicalReflectionPhase (nativeWordMatrices (w ij.1)),
      upperLetters (w ij.1)++lowerLetters (z ij.2))

theorem physicalMarkedTerms_eval {J K : Type} [Fintype J] [Fintype K]
    (r : State Q) (w : J→List (Bool × Q)) (z : K→List (Bool × Q))
    (c : J→ℂ) (d : K→ℂ) (M : Carrier Q) :
    evaluatePolynomial (twoSides r) (physicalMarkedTerms w z c d) M r r =
      (physicalHalfPolynomialEnd z d*M*(physicalHalfPolynomialEnd w c)ᴴ) r r := by
  classical
  unfold physicalMarkedTerms evaluatePolynomial
  rw [List.map_map]
  have hh :
      (List.map ((fun e => e.1 • word (twoSides r) e.2) ∘
        (fun ij : J×K =>
          (star (c ij.1)*d ij.2*physicalReflectionPhase (nativeWordMatrices (w ij.1)),
            upperLetters (w ij.1)++lowerLetters (z ij.2))))
        (Finset.univ.toList)).sum =
      ∑ ij : J×K, (star (c ij.1)*d ij.2*physicalReflectionPhase (nativeWordMatrices (w ij.1))) •
        word (twoSides r) (upperLetters (w ij.1)++lowerLetters (z ij.2)) := by
    simp only [Function.comp_def]
    rw [← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList]
    rfl
  rw [hh]
  simp only [Fintype.sum_prod_type,sum_apply,Matrix.sum_apply,smul_apply,Matrix.smul_apply,
    smul_eq_mul,word_append,mul_apply_eq_comp,word_upper_action,word_lower_action]
  exact native_physical_pair_polynomial w z c d M r

end TwistedVacuum
#print axioms TwistedVacuum.physicalMarkedTerms_eval
