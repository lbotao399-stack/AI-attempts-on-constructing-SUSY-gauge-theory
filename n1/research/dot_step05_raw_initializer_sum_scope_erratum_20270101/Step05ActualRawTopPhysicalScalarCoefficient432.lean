import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Exact ordinary coefficient of the physical all-three-color
quadratic sum, BEFORE any other physical site or H-average. -/
def rawTopPhysicalColorSquareCoeff432 (F:ℕ→Fin 3→ℝ)(k:ℕ):ℝ:=
  ∑a:Fin 3,∑j∈Finset.range (k+1),F j a*F (k-j) a

theorem rawTopPhysicalColorSquareZero432(F:ℕ→Fin 3→ℝ)(h:∀a,F 0 a=0):
    rawTopPhysicalColorSquareCoeff432 F 0=0:=by
  simp [rawTopPhysicalColorSquareCoeff432,h]
theorem rawTopPhysicalColorSquareOne432(F:ℕ→Fin 3→ℝ)(h:∀a,F 0 a=0):
    rawTopPhysicalColorSquareCoeff432 F 1=0:=by
  simp [rawTopPhysicalColorSquareCoeff432,Finset.sum_range_succ,h]
theorem rawTopPhysicalColorSquareTwo432(F:ℕ→Fin 3→ℝ)(h:∀a,F 0 a=0):
    rawTopPhysicalColorSquareCoeff432 F 2=∑a:Fin 3,(F 1 a)^2:=by
  unfold rawTopPhysicalColorSquareCoeff432
  apply Finset.sum_congr rfl
  intro a ha
  norm_num [Finset.sum_range_succ,h,pow_two]
theorem rawTopPhysicalColorSquareThree432(F:ℕ→Fin 3→ℝ)(h:∀a,F 0 a=0):
    rawTopPhysicalColorSquareCoeff432 F 3/2=∑a:Fin 3,F 1 a*F 2 a:=by
  unfold rawTopPhysicalColorSquareCoeff432
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  norm_num [Finset.sum_range_succ,h]
  ring
theorem rawTopPhysicalColorSquareFour432(F:ℕ→Fin 3→ℝ)(h:∀a,F 0 a=0):
    rawTopPhysicalColorSquareCoeff432 F 4/2=
      ∑a:Fin 3,(F 1 a*F 3 a+(1/2:ℝ)*(F 2 a)^2):=by
  unfold rawTopPhysicalColorSquareCoeff432
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  norm_num [Finset.sum_range_succ,h]
  ring

def rawTopPhysicalScalarSquareCoeff432 (g:ℕ→ℝ)(k:ℕ):ℝ:=
  ∑j∈Finset.range (k+1),g j*g (k-j)

/-- The true chord-squared correction is q²/4 through
degree four, with q=all-three-colour curvature square.
No independent fitted quartic coefficient is added. -/
def rawTopPhysicalWilsonHalfCoeff432 (F:ℕ→Fin 3→ℝ)(k:ℕ):ℝ:=
  rawTopPhysicalColorSquareCoeff432 F k/2+
    rawTopPhysicalScalarSquareCoeff432 (rawTopPhysicalColorSquareCoeff432 F) k/8

theorem rawTopPhysicalWilsonHalfThree432(F:ℕ→Fin 3→ℝ)(h:∀a,F 0 a=0):
    rawTopPhysicalWilsonHalfCoeff432 F 3=∑a:Fin 3,F 1 a*F 2 a:=by
  unfold rawTopPhysicalWilsonHalfCoeff432 rawTopPhysicalScalarSquareCoeff432
  rw [rawTopPhysicalColorSquareThree432 _ h]
  norm_num [Finset.sum_range_succ,rawTopPhysicalColorSquareZero432 _ h,
    rawTopPhysicalColorSquareOne432 _ h]
theorem rawTopPhysicalWilsonHalfFour432(F:ℕ→Fin 3→ℝ)(h:∀a,F 0 a=0):
    rawTopPhysicalWilsonHalfCoeff432 F 4=
      (∑a:Fin 3,(F 1 a*F 3 a+(1/2:ℝ)*(F 2 a)^2))+
      (1/8:ℝ)*(∑a:Fin 3,(F 1 a)^2)^2:=by
  unfold rawTopPhysicalWilsonHalfCoeff432 rawTopPhysicalScalarSquareCoeff432
  rw [rawTopPhysicalColorSquareFour432 _ h]
  norm_num [Finset.sum_range_succ,rawTopPhysicalColorSquareZero432 _ h,
    rawTopPhysicalColorSquareOne432 _ h,rawTopPhysicalColorSquareTwo432 _ h]
  ring

/-- Exact algebraic true chord residual, since the native
q=s−s²/4 holds for the same physical face. Remaining terms
have degree≥6 when s has zero coefficients through one. -/
theorem rawTopPhysicalWilsonChordResidual432(s q:ℝ)(h:q=s-s^2/4):
    s/2=q/2+q^2/8+s^3/16-s^4/128:=by rw [h];ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalWilsonHalfThree432
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalWilsonHalfFour432
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalWilsonChordResidual432
