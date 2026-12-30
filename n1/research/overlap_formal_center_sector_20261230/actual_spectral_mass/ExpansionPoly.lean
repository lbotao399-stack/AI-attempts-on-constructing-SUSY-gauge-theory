import Coefficients

/-! The exact mass-test coefficients of the original ordered client in ℂ[X]. -/
set_option autoImplicit false
noncomputable section
open Polynomial Majorana1655
namespace Actual1655.Spectral

def expansionPoly {d : ℕ} (p : Expansion ℂ d) : ℂ[X] :=
  ∑ j ∈ Finset.range (d+1), C (saturation p (unitAt j)) * (X^j * (1-X)^(d-j))

theorem expansion_eval {d : ℕ} (p : Expansion ℂ d) (m : ℂ) :
    (expansionPoly p).eval m = rawPolynomial p m := by
  simp [expansionPoly,rawPolynomial,eval_finsetSum]

theorem weight_coeff (k j i : ℕ) :
    ((X:ℂ[X])^j * (1-X)^k).coeff i = diffs k (unitAt i) j := by
  induction k generalizing j with
  | zero => simp [diffs,unitAt,coeff_X_pow,eq_comm]
  | succ k ih =>
    have eq : (X:ℂ[X])^j * (1-X)^(k+1) =
        X^j * (1-X)^k - X^(j+1) * (1-X)^k := by ring
    rw [eq,coeff_sub,ih,ih,diffs_succ,delta]

theorem expansion_coeff {d : ℕ} (p : Expansion ℂ d) (i : ℕ) :
    (expansionPoly p).coeff i = mass p (unitAt i) := by
  rw [mass_transform complexLaws.toLaws,saturation_finite,expansionPoly]
  simp only [finsetSum_coeff,coeff_C_mul,weight_coeff]

theorem oriented_square (p r : ℂ[X]) (one : p.eval 1 = 1) (one' : r.eval 1 = 1)
    (squares : ∀ m : ℂ, p.eval m ^ 2 = r.eval m ^ 2) : p = r := by
  have sq : p ^ 2 = r ^ 2 := Polynomial.funext (fun m => by rw [eval_pow,eval_pow,squares])
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq | eq
  · exact eq
  · rw [eq,eval_neg,one'] at one
    norm_num at one

#print axioms expansion_eval
#print axioms weight_coeff
#print axioms expansion_coeff
#print axioms oriented_square
end Actual1655.Spectral
