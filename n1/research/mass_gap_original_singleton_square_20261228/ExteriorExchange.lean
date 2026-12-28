import XuGap.RotatedResponse

/-!
# The exchange of two middle slots

The signed exchange for four fixed marks extends to every shifted
difference. It cancels the square of the factor minus i.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

open Equiv

variable {I : Type*} {N : ℕ}

def exteriorExchange (F : CBlock I → ℂ) : Prop :=
  ∀ (u v x y : I → ℂ) (A : CBlock I),
    wedgeStep u v (wedgeStep x y F) A = -wedgeStep u x (wedgeStep v y F) A

theorem exteriorExchange.step {F : CBlock I → ℂ} (hf : exteriorExchange F)
    (s t : I → ℂ) : exteriorExchange (fun A => -Complex.I * wedgeStep s t F A) := by
  have h (u v x y : I → ℂ) (A : CBlock I) :
      wedgeStep u v (wedgeStep x y (fun M => -Complex.I * wedgeStep s t F M)) A =
      -Complex.I * (wedgeStep u v (wedgeStep x y F) (A + exteriorPair s t) -
                    wedgeStep u v (wedgeStep x y F) A) := by
    simp only [wedgeStep,add_right_comm _ (exteriorPair x y) (exteriorPair s t),
      add_right_comm _ (exteriorPair u v) (exteriorPair s t)]
    ring
  intro u v x y A
  rw [h,h,hf u v x y,hf u v x y]
  ring

theorem four_exchange (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I) (u v x y : I → ℂ) :
    slotWord o A (appendedRows (appendedRows (0 : Matrix (Fin 0) I ℂ) x y) u v) =
    -slotWord o A (appendedRows (appendedRows (0 : Matrix (Fin 0) I ℂ) v y) u x) := by
  let B := appendedRows (appendedRows (0 : Matrix (Fin 0) I ℂ) v y) u x
  have he : B.submatrix (swap (0 : Fin 4) 3) id =
      appendedRows (appendedRows (0 : Matrix (Fin 0) I ℂ) x y) u v := by
    ext i j
    fin_cases i <;> simp [B,swap_apply_def,appendedRows,Fin.append,Fin.addCases]
    rw [dif_neg (by decide)]
  rw [← he,slotWord_permutation o hn,permutationWeight,Perm.sign_swap (by decide)]
  simp [B]

theorem doubleProbe_exchange [Fintype I] [DecidableEq I] (o : I ≃ Fin N) (hn : 0 < N) :
    exteriorExchange (doubleProbe o) := by
  have h (u v : I ⊕ I → ℂ) : wedgeStep u v (doubleProbe o) =
      fun A => slotWord (jointOrder o) A (appendedRows (0 : Matrix (Fin 0) (I ⊕ I) ℂ) u v) :=
    funext fun A => wedgeStep_word _ (by omega) u v A _
  intro u v x y A
  rw [h,h,wedgeStep_word _ (by omega),wedgeStep_word _ (by omega),four_exchange _ (by omega)]

end XuGap

#print axioms XuGap.exteriorExchange.step
#print axioms XuGap.four_exchange
#print axioms XuGap.doubleProbe_exchange
