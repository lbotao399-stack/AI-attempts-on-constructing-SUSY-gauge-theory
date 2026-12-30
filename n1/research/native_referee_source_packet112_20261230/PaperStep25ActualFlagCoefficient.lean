import PaperStep25WholeFlagDerivative
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The genuine flag generating polynomial has one variable per
actual distinct flag. Its square-free full coefficient equals the
actual whole roster product, including the empty roster. No
factorials, repeat flags or ratio through the empty coefficient. -/
noncomputable section
open scoped BigOperators
namespace Paper.Step25ActualFlagCoefficient
open Paper.Step25WholeFlagDerivative
open MvPolynomial
variable {I:Type*} [DecidableEq I]

def exponents (D:Finset I):I→₀ℕ:=∑ i∈D,Finsupp.single i 1

theorem exponents_apply (D:Finset I) (i:I):
    exponents D i=if i∈D then 1 else 0:=by
  classical
  simp [exponents,Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem exponents_inj {D S:Finset I} (h:exponents D=exponents S):D=S:=by
  ext i
  have he:=congrArg (fun f:I→₀ℕ=>f i) h
  rw [exponents_apply,exponents_apply] at he
  by_cases hD:i∈D <;> by_cases hS:i∈S <;> simp_all

def flagPolynomial (D:Finset I) (G:I→ℝ→ℂ) (x:ℝ):MvPolynomial I ℂ:=
  ∏ i∈D,(1+monomial (Finsupp.single i 1) (G i x))

theorem flagMonomial (D:Finset I) (g:I→ℂ):
    (∏ i∈D,monomial (Finsupp.single i 1) (g i):MvPolynomial I ℂ)=
      monomial (exponents D) (∏ i∈D,g i):=by
  classical
  induction D using Finset.induction_on with
  | empty=>simp [exponents]
  | @insert i D hi ih=>
    simp only [Finset.prod_insert hi,ih,monomial_mul,exponents,Finset.sum_insert hi]

theorem actual_flag_expand (D:Finset I) (G:I→ℝ→ℂ) (x:ℝ):
    flagPolynomial D G x=∑ A∈D.powerset,monomial (exponents A) (coefficient A G x):=by
  rw [flagPolynomial,Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro A _
  exact flagMonomial A (fun i=>G i x)

theorem actual_full_coefficient (D:Finset I) (G:I→ℝ→ℂ) (x:ℝ):
    coeff (exponents D) (flagPolynomial D G x)=coefficient D G x:=by
  classical
  rw [actual_flag_expand]
  simp only [coeff_sum,coeff_monomial]
  rw [Finset.sum_eq_single D]
  · simp
  · intro A _ hAD
    rw [if_neg (fun h=>hAD (exponents_inj h))]
  · intro hD
    exact (hD (Finset.mem_powerset.mpr (Finset.Subset.rfl))).elim

theorem actual_full_coefficient_derivative {D:Finset I} {G:I→ℝ→ℂ} {G':I→ℂ} {x:ℝ}
    (hG:∀ i∈D,HasDerivAt (G i) (G' i) x):
    HasDerivAt (fun t=>coeff (exponents D) (flagPolynomial D G t))
      (∑ i∈D,(∏ j∈D.erase i,G j x)*G' i) x:=by
  have he:(fun t=>coeff (exponents D) (flagPolynomial D G t))=coefficient D G:=by
    funext t
    exact actual_full_coefficient D G t
  rw [he]
  exact coefficient_derivative hG

end Paper.Step25ActualFlagCoefficient
#print axioms Paper.Step25ActualFlagCoefficient.exponents_apply
#print axioms Paper.Step25ActualFlagCoefficient.exponents_inj
#print axioms Paper.Step25ActualFlagCoefficient.flagMonomial
#print axioms Paper.Step25ActualFlagCoefficient.actual_flag_expand
#print axioms Paper.Step25ActualFlagCoefficient.actual_full_coefficient
#print axioms Paper.Step25ActualFlagCoefficient.actual_full_coefficient_derivative
