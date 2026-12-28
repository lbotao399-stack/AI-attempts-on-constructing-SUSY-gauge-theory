import XuGap.ActualMicroscopicRowsU01
import XuGap.FullMajorana

/-!
# Exact Weyl-spin convention in the canonical regulator
-/

noncomputable section
open Matrix Equiv
open scoped Kronecker
namespace XuGap
open ActualFiniteSU2OverlapU01

def spinNumber : ChiralPair ≃ Fin 4 := finProdFinEquiv

theorem spinNumber_rank (h i : Fin 2) : (spinNumber (h,i)).val = i.val + 2*h.val := rfl

theorem spinNumber_grade (s t : ChiralPair) :
    gradingSpin (spinNumber s) (spinNumber t) = boxChir s t := by
  rcases s with ⟨a,b⟩
  rcases t with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [spinNumber,gradingSpin,boxChir,sigmaZ,kronecker_apply,Matrix.one_apply,
      finProdFinEquiv,Matrix.cons_val_succ]

theorem spinNumber_real (s t : ChiralPair) :
    spinJ (spinNumber s) (spinNumber t) = boxJ s t := by
  rcases s with ⟨a,b⟩
  rcases t with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [spinNumber,spinJ,boxJ,skewTwo,kronecker_apply,Matrix.one_apply,
      finProdFinEquiv,Matrix.cons_val_succ]

theorem spinNumber_gamma (i : Fin 4) (s t : ChiralPair) :
    gammaSpin i (spinNumber s) (spinNumber t) = boxGamma i s t := by
  rcases s with ⟨a,b⟩
  rcases t with ⟨c,d⟩
  have he : boxGamma i = ![sigmaY ⊗ₖ sigmaX,sigmaY ⊗ₖ sigmaY,sigmaY ⊗ₖ sigmaZ,
      sigmaX ⊗ₖ (1 : CBlock (Fin 2))] i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [boxGamma_last]
      rfl
    · rw [boxGamma_first]
      fin_cases j <;> rfl
  rw [he]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [spinNumber,gammaSpin,sigmaX,sigmaY,sigmaZ,kronecker_apply,
      Matrix.one_apply,finProdFinEquiv,Matrix.cons_val_succ,Complex.I_mul_I]

end XuGap

#print axioms XuGap.spinNumber_rank
#print axioms XuGap.spinNumber_grade
#print axioms XuGap.spinNumber_real
#print axioms XuGap.spinNumber_gamma
