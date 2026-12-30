import XuGap.WardDefectLimit
import XuGap.WardGramPressure

/-!
# Truncate the soft determinant after a fixed number of active slots

The sum is symmetric and positive. A specified set of slots replaces
only its own singular values by the threshold.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (p q : ℕ) (b : ℝ)

def monomial (u : Finset I) := raised (singular A) u b ^ (2*p)

theorem monomial_nn (u : Finset I) : 0 ≤ monomial A p b u := by
  unfold monomial
  rw [show 2*p = p*2 by omega,pow_mul]
  exact sq_nonneg _

def retained := ∑ u : Finset I, if u.card ≤ q then monomial A p b u else 0

theorem retained_nn : 0 ≤ retained A p q b :=
  Finset.sum_nonneg (fun i _ => by split; exact monomial_nn _ _ _ _; exact le_rfl)

theorem single_term (u : Finset I) (hu : u.card ≤ q) :
    monomial A p b u ≤ retained A p q b := by
  unfold retained
  have h := Finset.single_le_sum
    (f := fun v : Finset I => if v.card ≤ q then monomial A p b v else 0)
    (fun i _ => by dsimp only; split; exact monomial_nn _ _ _ _; exact le_rfl)
    (Finset.mem_univ u)
  simpa only [if_pos hu] using h

theorem monomial_formula (u : Finset I) :
    monomial A p b u = (b^(2*p))^u.card * ∏ i ∈ uᶜ, levels A i ^ p := by
  rw [monomial,raised,mul_pow,pow_right_comm,← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => by rw [pow_mul,singular_sq])

theorem expansion (s : ℝ) :
    ‖(smooth A p (s*b)).det‖ =
      ∑ u : Finset I, (s^(2*p))^u.card * monomial A p b u := by
  rw [smooth_volume]
  have he (i : I) : band A p (s*b) i = (s*b)^(2*p) + levels A i ^ p := add_comm _ _
  simp only [he]
  rw [Finset.prod_add]
  have hu : (Finset.univ : Finset I).powerset = Finset.univ := by
    ext u
    simp
  rw [hu]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_const,monomial_formula,mul_pow,mul_pow,Finset.compl_eq_univ_sdiff,mul_assoc]

#print axioms XuGap.WardDefect.monomial
#print axioms XuGap.WardDefect.monomial_nn
#print axioms XuGap.WardDefect.retained
#print axioms XuGap.WardDefect.retained_nn
#print axioms XuGap.WardDefect.single_term
#print axioms XuGap.WardDefect.monomial_formula
#print axioms XuGap.WardDefect.expansion

end XuGap.WardDefect
