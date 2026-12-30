import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual four-axis angular stress profile coefficient, before any
gauge expectation. The physical source supplies the conserved symmetric
stress, its tensor Ward, and the nested separated shell identity.
Here only the exact finite vector/momentum/profile algebra is proved. -/
namespace XuGap.ActualStressMoment851
open scoped Matrix BigOperators
abbrev E4 := Fin 4 → ℝ
abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

def outer (u v : E4) : M4 := fun i j => u i * v j

def orbitalGrad (A Hess : M4) (x g : E4) : E4 :=
  A.transpose *ᵥ g + Hess *ᵥ (A *ᵥ x)

def rotatedProfile (A B Hess : M4) (x g : E4) : M4 :=
  outer (A *ᵥ g) (B *ᵥ x) +
  outer g ((A*B) *ᵥ x) -
  outer g ((B*A) *ᵥ x) -
  outer (Hess *ᵥ (A *ᵥ x)) (B *ᵥ x)

theorem stress_moment_coefficient (A B Hess : M4) (x g : E4)
    (hA : A.transpose = -A) :
    rotatedProfile A B Hess x g =
      outer g ((A*B-B*A) *ᵥ x)-outer (orbitalGrad A Hess x g) (B *ᵥ x) := by
  unfold rotatedProfile orbitalGrad
  rw [hA,Matrix.neg_mulVec,Matrix.sub_mulVec]
  ext i j
  simp only [outer,Matrix.add_apply,Matrix.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
  ring

def momentDiv (B Θ : M4) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, B j i * Θ i j

theorem symmetric_skew_moment_div_zero (B Θ : M4)
    (hB : B.transpose = -B) (hΘ : Θ.transpose = Θ) :
    momentDiv B Θ = 0 := by
  have hb (i j : Fin 4) : B i j = - B j i := by
    have h := congrArg (fun M : M4 => M j i) hB
    exact h
  have ht (i j : Fin 4) : Θ j i = Θ i j := by
    have h := congrArg (fun M : M4 => M i j) hΘ
    exact h
  have h : momentDiv B Θ = -momentDiv B Θ := by
    calc
      _ = ∑ i : Fin 4, ∑ j : Fin 4, B i j * Θ j i := by
        unfold momentDiv
        exact Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ j : Fin 4, -(B j i * Θ i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hb i j,ht i j]
        ring
      _ = _ := by simp [momentDiv,Finset.sum_neg_distrib]
  linarith

theorem reflection_moment_sign (sρ sσ sμ : ℝ) (h : sμ*sμ=1) :
    (sρ*sμ)*(sμ*sσ)=sρ*sσ := by
  calc
    _=sρ*(sμ*sμ)*sσ:=by ring
    _=_:=by rw [h]; ring

end XuGap.ActualStressMoment851
#print axioms XuGap.ActualStressMoment851.stress_moment_coefficient
#print axioms XuGap.ActualStressMoment851.symmetric_skew_moment_div_zero
#print axioms XuGap.ActualStressMoment851.reflection_moment_sign
